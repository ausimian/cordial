# Cordial — Architecture & Lynx Verification Plan

Architecture and formal verification plan for **Cordial**, an Elixir/OTP library that communicates with `usbmuxd`, connects to and authenticates with `lockdownd` (including mid-stream TLS upgrade), and opens tunnels to iOS device services (AFC, `installation_proxy`, `syslog_relay`, etc.) using **`Pealist` (`~> 0.3.0`, already Lynx-verified)** for Apple Property List encoding/decoding and **Lynx** (`~> 0.3.0`, Lean `leanprover/lean4:v4.36.0`) for Lean 4 kernel-verified laws.

---

## 1. Lynx Capabilities & Constraints Guiding This Design

Lynx translates compiled BEAM bytecode (plus reachable dependencies) to Lean 4 at five embedding levels:

1. **`pure`** — pure functions (exceptions modeled in `Except`). Fastest elaboration, full Lean kernel verification, symbolic proofs over all inputs.
2. **`apply`** — higher-order / dynamic calls (`mod.fun(args)`), resolved through a whole-program function table (`dynamic &Mod.fun/arity`).
3. **`sequential`** — single process with process dictionary, `self()`, `make_ref()`.
4. **`concurrent`** — processes, messaging, links, monitors, exit signals, timers, ETS, atomics; checked over all interleavings (`ensures:`) or existential reachability (`reaches:`).
5. **`server_law`** — `GenServer` + `Lynx.Client` verification in three modes:
   - **Bounded (`bound: [turns: k, instances: n]`)**: exhaustive model checking (`lynx_check` / `lynx_counterexample`) with `:invariants`, `:ensures`, and `:reaches`. Verifies no server crash, no hung/crashed client, and no leaked processes.
   - **Unbounded turns (`bound: [turns: :infinity, instances: n]`)**: state-space closure (up to PID/ref renaming, usually `trust: :native`). Proves `:invariants` hold forever and no deadlock occurs; supports `history: {Collector, arg}` (`Lynx.Collector`) for ghost history state. Requires finite state, mailboxes, and histories.
   - **Unbounded clients & turns (`bound: :infinity`)**: manual inductive proofs over runs (`Lynx.Servers.invariably_root` / `Lynx.Servers.invariably_of_receives`) checked purely by Lean's kernel (no `trust: :native`).

### Key Boundaries
- **No external I/O, sockets, ports, crypto NIFs, or distribution**: `:gen_tcp`, `:ssl`, `:public_key`, `:crypto`, and multi-node Erlang are not modeled (`node()` is always `:nonode@nohost`).
- **`server_law` models `GenServer`, not `:gen_statem`**: any state-machine logic destined for a `:gen_statem` (or `GenServer`) should live in a pure Sans-I/O state machine module so Lynx can verify it directly at the `pure` level.
- **Temporal properties (`A ~> B`)**: Lynx has no LTL/CTL/fairness logic.
  - *Safety / past-time ordering* ("always `P`", "`B` only happens after `A`") → `:invariants` + `Lynx.Collector` (`history:`).
  - *Bounded liveness / eventual cleanup* ("every run ends with no orphaned callers/monitors") → finite `bound: [turns: k, instances: n]` + `:ensures`.
  - *Existential reachability* ("some run reaches `B`") → bounded `:reaches`.
  - *Unbounded liveness / starvation freedom over infinite runs* → not directly expressible; pair unbounded safety laws with bounded `:ensures` laws.
- **`cutoff` is for unreachable branches, not stubbing**: `cutoff &Mod.fun/arity` replaces the function with uncatchable `Lynx.Exception.exhausted`. Live socket/codec seams must use **dependency injection** (`Transport` / `Codec` behaviour modules registered via `dynamic`), not `cutoff`.

---

## 2. Three-Layer Architecture (Strictly Acyclic DAG)

Enforce a strict acyclic module graph (`Types/Error` → `Wire` → `Machine` → `Server` → `Transport/App`) because Lynx rejects cyclic module calls. See [API_DESIGN.md](./API_DESIGN.md) for the complete public API surface.

```text
lib/cordial/
├── error.ex                      # Layer 0: %Cordial.Error{reason, detail} (leaf defexception; lazy message/1)
├── device.ex                     # Layer 0: %Cordial.Device{} struct (leaf data type)
│
├── wire/                         # Layer 1: Pure (Lynx `law`, kernel-checked)
│   ├── mux_frame.ex              # usbmuxd 16-byte LE header + Pealist plist framing, htons port swap
│   ├── length_frame.ex           # 4-byte BE length-prefixed plist framing (lockdownd & services)
│   ├── null_frame.ex             # Null-delimited framing (syslog_relay)
│   ├── afc_frame.ex              # AFC 40-byte LE `CFA6LPAA` framing + status/NUL/KV codecs
│   ├── cd_tunnel.ex              # CoreDeviceProxy `CDTunnel` framing, MTU/port/netmask validation
│   ├── ipv6_frame.ex             # Raw IPv6 packet framing & incremental feed/3 over CoreDeviceProxy
│   ├── http2.ex                  # HTTP/2 preface & frame codecs for RemoteXPC + incremental feed/3
│   ├── xpc.ex                    # RemoteXPC 24-byte wrapper & binary XPC v5 object codecs
│   └── buffer.ex                 # Incremental TCP chunk accumulator: feed(buf, chunk) -> {frames, rest}
│
├── machine/                      # Layer 1: Pure Sans-I/O state machines (Lynx `law`)
│   ├── afc.ex                    # Read-only AFC single-exchange correlation & error/close transitions
│   ├── backoff.ex                # Capped exponential backoff with downward integer-permille jitter & retryability
│   ├── device_registry.ex        # Pure fold over Attached/Detached events (returns removed Device on Detach)
│   ├── lockdown.ex               # QueryType -> Pair/StartSession -> TLS upgrade -> StartService -> StopSession
│   ├── remote_xpc.ex             # Single-exchange RemoteXPC discovery over HTTP/2 + XPC with isolated stream buffers
│   └── syslog.ex                 # Credit-based `:active` flow control (`true | false | :once | n`) + FIFO queue
│
├── transport.ex                  # Behaviour seam: connect/send/recv/setopts/upgrade_tls/close/handle_msg
├── codec.ex                      # Behaviour seam: framing + encode/decode (Pealist in prod, lightweight in server_law)
│
├── server/                       # Layer 2: GenServer orchestration (Lynx `server_law`)
│   ├── monitor.ex                # Long-lived usbmuxd `Listen` stream + `{pid, tag, mon_ref}` subscribers
│   └── syslog.ex                 # GenServer driving `Machine.Syslog` with injected `transport` & consumer monitor
│
├── transport/                    # Layer 3: Thin I/O & crypto shell (ExUnit / integration tests)
│   ├── socket.ex                 # :gen_tcp ({:local, "/var/run/usbmuxd"}) + :ssl.connect upgrade
│   ├── pair_record.ex            # PEM/DER certificate & key extraction for :ssl options
│   └── smol_net.ex               # Optional SmolNet TCP-over-IPv6 transport seam for RSD tunnels
│
├── application.ex                # Layer 3: Starts `Cordial.Syslog.Supervisor`, `Cordial.RSD.Supervisor`, + opt-in `Cordial.Monitor.Supervisor`
├── channel.ex                    # Layer 3: Transport-agnostic `{transport, sock}` wrapper + plist helpers
├── monitor.ex                    # Layer 3: Opt-in public wrapper for one-shot & reconnecting monitors
├── monitor/supervisor.ex         # Layer 3: `:rest_for_one` supervisor over worker `DynamicSupervisor` & `Monitor.Coordinator`
├── monitor/coordinator.ex        # Layer 3: Reconnection & device reconciliation coordinator around `Server.Monitor`
├── lockdown.ex                   # Layer 3: Synchronous client driving `Machine.Lockdown` in the caller (`connect/2`, `start_session/2`)
├── lockdown/conn.ex              # Layer 3: Opaque unauthenticated connection value
├── session.ex                    # Layer 3: Opaque authenticated session value
├── rsd.ex                        # Layer 3: Opaque scoped RSD handle (`open/1,2`, `with_tunnel/2,3`, `services/1`, `info/1`, `refresh/1,2`, `open_service/2,3`, `with_service/3,4`, `close/1,2`, `controlling_process/2`)
├── rsd/service.ex                # Layer 3: Typed RSD service descriptor (`%Cordial.RSD.Service{}`)
├── rsd/remote_xpc.ex             # Layer 3: Internal synchronous caller-driven driver for `Machine.RemoteXPC`
├── rsd/tunnel.ex                 # Layer 3: Supervised CoreDeviceProxy L3 IPv6 tunnel worker, directory cache, service lookup, and refresh lease coordinator
├── afc.ex                        # Layer 3: Read-only AFC client over caller-owned `Channel`
├── afc/file.ex                   # Layer 3: Opaque scoped read-only AFC file handle
├── afc/file_info.ex              # Layer 3: Parsed `OP_GET_FILE_INFO` metadata struct
├── diagnostics.ex                # Layer 3: `com.apple.mobile.diagnostics_relay` client
└── syslog.ex                     # Layer 3: Blocking `stream/2` + supervised unlinked `open/3`
```

### Key Seams

#### A. Pure Sans-I/O `Machine.Lockdown`
Models the full `lockdownd` lifecycle, including the mid-connection TLS upgrade after `StartSession` returns `EnableSessionSSL: true`:

```elixir
defmodule Cordial.Machine.Lockdown do
  # phases: :connected | :starting_session | :upgrading_tls | :session_active | :stopping | :closed
  defstruct phase: :connected,
            session_id: nil,
            ssl_enabled?: false,
            pending: nil      # the request in flight, or :upgrading_tls

  # Pure transition: step(state, event) -> {next_state, actions}
  # One request at a time: a second request while one is in flight is
  # rejected with :busy and emits no wire frame.
  # events:
  #   {:request, :query_type}
  #   {:request, {:get_value, domain, key}}
  #   {:request, {:pair | :validate_pair | :unpair, pair_record}}
  #   {:request, {:start_session, host_id, system_buid, pair_record}}
  #   {:request, {:start_service, service_name}}
  #   {:request, :stop_session}
  #   {:frame, decoded_msg}
  #   :tls_upgraded
  #   {:tls_failed, reason}
  #   :timeout
  #   :closed
  #   {:error, reason}
  #
  # actions:
  #   {:send, message}
  #   {:upgrade_tls, pair_record}
  #   {:reply, result}
  #   :close
end
```

- Pass `pair_record` through `Machine.Lockdown` as an **opaque term**; only `Transport.Socket` / `Transport.PairRecord` (Layer 3) parses PEM/DER keys for `:ssl`.
- Return `{:error, %Cordial.Error{reason: ..., detail: ...}}` directly from Layers 1 and 2 using only structured fields (atoms/small terms); keep human-readable string formatting strictly lazy inside `Cordial.Error.message/1` so verified layers never pull in `Inspect`/`String.Chars` protocol dispatch.

#### B. Normalized `Transport` Behaviour
Normalizes `:gen_tcp` and `:ssl` socket messages into uniform events so the servers and `FakeTransport` share identical message handling:

```elixir
defmodule Cordial.Transport do
  @callback connect(endpoint :: term(), timeout()) :: {:ok, sock :: term()} | {:error, term()}
  @callback send(sock :: term(), payload :: iodata(), timeout()) :: :ok | {:error, term()}
  @callback upgrade_tls(sock :: term(), creds :: term(), timeout()) ::
              {:ok, sock :: term()} | {:error, term()}
  @callback close(sock :: term()) :: :ok

  # Maps {:tcp, s, bin} / {:ssl, s, bin} / {:tcp_closed, s} / {:ssl_closed, s} / errors
  # into {:data, bin} | :closed | {:error, term()} | :ignore
  @callback handle_msg(msg :: term(), sock :: term()) ::
              {:data, binary()} | :closed | {:error, term()} | :ignore
end
```

#### C. Injectable `Codec` Seam
- In production and Layer 1 pure laws, use `Pealist` (`~> 0.3.0`)-backed `Wire.LengthFrame` / `Wire.MuxFrame`. Because `Pealist` is itself Lynx-verified, Layer 1 pure laws compose directly with `Pealist` without stubbing or cutoffs.
- In Layer 2 `server_law`s, inject a lightweight tuple codec so `lynx_check` explores thousands of process interleavings quickly instead of parsing XML plists on every transition step.

#### D. Connecting to Device Services
1. Call `Cordial.Lockdown.start_service(session, service_name)` → `{:ok, %{port: port, ssl?: ssl?}}`.
2. Open a new `usbmuxd` connection and send `Connect` (byte-swapped `port`); a `Result` of `0` leaves the socket as the tunnel.
3. If `ssl? == true`, call `transport.upgrade_tls(sock, pair_record, timeout)`.
4. Wrap `{transport, sock}` in `%Cordial.Channel{}` and hand it to the caller or service client (including `Diagnostics`, `Syslog`, and future `CoreDeviceProxy` / RSD tunnels).

`Cordial.Lockdown` has no server. It steps `Machine.Lockdown` in the calling
process and performs each action on a passive socket: write the request,
read one reply by exact length, upgrade to TLS, close. A connection and a
session are opaque values (`Cordial.Lockdown.Conn`, `Cordial.Session`). The
laws cover the machine. ExUnit covers the driver, including deadlines,
socket ownership, close-on-failure and real TLS.

---

## 3. Proof Plan by Layer

### Layer 1 — Pure `law`s (Kernel-Checked, Symbolic Over All Inputs)

Keep pure laws in their own `laws` blocks (separate from concurrent/server laws) so the shared anonymous-function table never pulls them out of the `pure` embedding level.

1. **`Wire.MuxFrame`, `Wire.LengthFrame`, `Wire.NullFrame`, `Wire.AFCFrame`, & `Wire.Buffer`**
   - **Port byte-swap (`htons`) involution**: `swap16(swap16(p)) === p` for `0 <= p <= 65535`, and output bounds `0 <= swap16(p) <= 65535`.
   - **Header / frame roundtrip**: `decode(encode(frame)) === {:ok, frame}` for valid headers/payloads (leveraging `Pealist` for plist frames, and validating `CFA6LPAA` magic, length invariants, `max_frame_size`, and strict `OP_DATA` for `Wire.AFCFrame`).
   - **Framing totality**: `Buffer.feed/2` returns cleanly (never raises) on arbitrary binary input (including malformed length prefixes / oversized frames) across `:mux`, `:length`, `:null`, and `:afc`.
   - **TCP fragmentation invariance**: feeding `a <> b` into `Buffer.feed/2` (and `Wire.NullFrame`) yields the exact same extracted frames and remaining buffer as feeding `a` then `b`, for all binaries `a` and `b`, across all four formats.

2. **`Wire.CDTunnel`, `Wire.IPv6Frame`, & `CDTunnel.Transition`** (`laws/cd_tunnel_ipv6_laws_test.exs`, postludes `laws/postlude/{cd_tunnel,ipv6_frame,cd_tunnel_transition}`)
   - **`CDTunnel` (9 laws, `laws/postlude/cd_tunnel`)**:
     - Raw roundtrip (`encode_raw` → `decode_raw`), split header/body roundtrip (`decode_header` → `decode_body`), trailing byte preservation (`take_raw`), oversized payload rejection (`:frame_too_large`), bad 8-byte magic rejection (`:bad_cdtunnel_magic`), and `take_raw` fragmentation invariance with bounded retained partials (`byte_size(rest) < 10 + max_frame_size` and `< 10 + 65_535`).
     - Handshake parameter validation bounds: `negotiate_mtu/2` bounds (`1_280 <= mtu <= min(answered, requested, 65_535)`), `validate_port/1` exact `1..65_535` acceptance vs `:invalid_rsd_port` rejection, and `netmask_prefix_length/1` returning `0..128` or `{:error, %Cordial.Error{reason: :tunnel_error}}` for all 8-word IPv6 masks.
   - **`IPv6Frame` (6 laws, `laws/postlude/ipv6_frame`)**:
     - Header/body and raw packet roundtrip + trailing byte preservation (`decode_header`, `decode_body`, `decode_raw`, `take_raw`), non-IPv6 version rejection (`{:unexpected_ip_version, version}`), oversized packet rejection (`:frame_too_large`), `IPv6Frame.feed/3` totality with bounded partial remainder (`byte_size(rest) < max_frame_size`), TCP fragmentation invariance across arbitrary `initial`, `a`, `b`, and valid prefix preservation when a malformed version byte follows a valid packet.
   - **`CDTunnel.Transition` (1 law, `laws/postlude/cd_tunnel_transition`)**:
     - Coalesced handshake-to-IPv6 handoff: `CDTunnel.take_raw/2` leaves any trailing coalesced IPv6 packet intact so `IPv6Frame.take_raw/2` extracts it with trailing bytes preserved.

3. **`Wire.HTTP2` & `Wire.XPC`** (`laws/http2_xpc_laws_test.exs`, postludes `laws/postlude/{http2,http2_feed,xpc}`)
   - **Verified HTTP/2 subset** (`Wire.HTTP2`):
     - Frame round-trips and payload extraction (`encode_frame` → `decode_frame` and payload decoder) for `DATA` (valid stream ID `1..2^31-1`, bounded payload, `end_stream` bool → `decode_data_payload/1`), `HEADERS` (valid stream ID `1..2^31-1`, bounded header block, `END_HEADERS` set, `end_stream` bool → `decode_headers_payload/1`), `SETTINGS ACK` (for any `max_frame_size >= 0`), `WINDOW_UPDATE` (valid stream ID `0..2^31-1`, positive increment `1..2^31-1` → `decode_window_update/1`), `RST_STREAM` (valid stream ID `1..2^31-1`, 32-bit error code → `decode_rst_stream/1`), and `PING ACK` (8-byte opaque payload on stream 0 → `decode_ping/1`).
     - Bound and control-frame constraint rejection: `SETTINGS ACK` with non-empty payload (`:invalid_settings_ack`), oversized payloads exceeding `max_frame_size` (`:frame_too_large`), incomplete headers (`< 9` bytes → `{:more, buf}`), `DATA` on stream 0 (`{:invalid_stream_id, :data, 0}`), and `SETTINGS` on non-zero stream IDs (`{:invalid_stream_id, :settings, stream_id}`).
     - Incremental accumulator totality (`HTTP2.feed/3` returns `{:ok, frames, rest}` or `{:error, frames, %Cordial.Error{reason: :invalid_frame}}` for all binaries and non-negative `max_frame_size`) and fragmentation invariance (`feed(init, a <> b, max) === feed(init, a, max) |> feed(b, max)` across all binaries `init`, `a`, `b`, including padding, priority, `WINDOW_UPDATE`, and `SETTINGS` validation).
   - **Verified XPC subset** (`Wire.XPC`):
     - Wrapper round-trips (`encode_message/3` → `decode_message/1`) for header-only messages (`body: nil`, arbitrary 64-bit message ID and 32-bit flags) and empty-dictionary control messages (`body: %{}`, arbitrary 64-bit message ID, automatic `always_set` flag).
     - Object v5 scalar/wire-distinction round-trips (`encode_object` → `decode_object`) preserving `XPC_NULL` (`nil`, for any `max_body_size >= 12` and `max_depth >= 0`), booleans (`XPC_BOOL`), signed 64-bit integers (`-2^63..2^63-1`), unsigned 64-bit integers (`{:unsigned, 0..2^64-1}`), signed 64-bit nanosecond dates (`{:date, -2^63..2^63-1}`), 16-byte UUIDs (`{:uuid, <<_::128>>}`), and arbitrary 4-byte-padded binary data (`{:data, bin}`).
     - Incomplete input, bounds, and container-integrity rejection: `take_message/2` on incomplete headers (`< 24` bytes → `{:more, buf}`), incomplete bodies (`byte_size(partial) < body_len` → `{:more, buf}`), oversized wrapper bodies (`:frame_too_large`), and bad wrapper magic (`:invalid_xpc_header`); `decode_object/2` on oversized bodies (`:frame_too_large`), trailing bytes after a root value (`:trailing_xpc_data`), invalid array/dictionary container byte lengths (`< 4` or non-4-byte-aligned → `:invalid_xpc_container_length`), and exceeding `max_depth` on both encode and decode (`:xpc_max_depth`).
   - **Covered by ExUnit (outside the symbolic Lynx subset)**: IEEE-754 finite/non-finite double encoding/decoding, arbitrary-depth nested dictionaries and arrays, duplicate dictionary keys, NUL-free UTF-8 strings/keys, file-transfer payloads, `HPACK`-level headers (not part of Layer 1), and cross-validation against independently sourced macOS `libxpc` serialization vectors and hand-checked RFC 9113 vectors.

4. **`Machine.DeviceRegistry`**
   - `Detached` always removes the device ID from the registry and returns the removed `%Cordial.Device{}` when present.
   - `Attached` followed by lookup returns the device.
   - Duplicate `Attached` / unknown `Detached` never corrupts or crashes registry state.

5. **`Machine.Backoff`**
   - **Effective delay bounds**: for all valid `initial_delay > 0`, `max_delay >= initial_delay`, `jitter_permille` in `0..1000`, `attempt >= 0`, and `sample_permille` in `0..1000`, `next_delay/2` returns `{:ok, delay, next_state}` with `0 <= delay <= max_delay` and `next_state.attempt === attempt + 1`.
   - **Downward jitter spread bounds**: for all `attempt >= 0`, `delay` stays within `[initial_delay - div(initial_delay * jitter_permille, 1000), max_delay]`.
   - **Exhaustion and reset**: at `attempt === max_attempts` (`max_attempts > 0`), `next_delay/2` returns `:exhausted`; after `reset/1`, `attempt === 0` and `next_delay/2` succeeds within `0..max_delay`.
   - **Zero-jitter doubling & cap**: with `jitter_permille: 0`, the first steps equal `initial_delay` and `min(initial_delay * 2, max_delay)`.
   - **Retryability classification**: `:closed`, `:transport_error`, and `:timeout` are retryable; any other atom reason (`:usbmux_error`, `:invalid_frame`, `:invalid_option`, `:invalid_state`, and symbolically all other atoms) is terminal.

6. **`Machine.Lockdown`**
   - **Authentication gating**: `{:start_service, _}` and `:stop_session` in `:connected` reply `:not_authenticated`, emit no wire frame and leave the state unchanged.
   - **Port range**: a `StartService` reply is accepted exactly when its port is in `1..65_535`.
   - **No cleartext after SSL required**: when the `StartSession` reply has `EnableSessionSSL: true`, the machine enters `:upgrading_tls`, emits only `{:upgrade_tls, pair_record}`, and rejects any request with `:busy` without a `{:send, _}` until `:tls_upgraded` is processed.
   - **TLS failure closes**: `{:tls_failed, reason}` during the upgrade fails the request and emits `:close`.
   - **A rejected `StartSession` stays usable**: an error reply returns the machine to its initial state.
   - **Session ID**: `StopSession` always sends the exact `session_id` of the active session.
   - **`StopSession` always closes**: any reply, with or without TLS, ends in `:closed` with a `:close` action.
   - **A timeout in flight closes**: `:timeout` with a request pending fails it and emits `:close`. With nothing pending it is ignored.

7. **`Machine.Syslog`**
   - **Credit conservation**: under `active: :once`, emits at most 1 `{:deliver, entry}`; under integer `active: n`, emits at most `n` entries and emits `:passive` exactly when credit reaches `0`.
   - **Backpressure invariant**: never emits `:pull_socket` while `active == false` or integer `credit == 0`, nor when the parsed-entry queue is non-empty.
   - **FIFO preservation across chunks**: entries buffered from an earlier multi-entry chunk are delivered in exact arrival order when credit is replenished.
   - **Clean termination & deferred framing errors**: `:closed` or `{:error, err}` notifies the consumer and transitions cleanly to `:closed`. When a chunk yields valid prefix entries beyond remaining credit before a framing error, `:close` is emitted immediately and the machine enters `{:draining, err}` (`active == false`, `socket_armed? == false`, non-empty `queue`) until subsequent credit grants drain the prefix and emit `{:notify_error, err}`.

8. **`Machine.AFC`**
   - **Packet correlation**: replying with `got_num !== expected_num` fails the pending request with `{:invalid_frame, {:packet_num_mismatch, expected_num, got_num}}`, transitions to `:closed`, and emits `:close`.
   - **Recoverable status errors**: a matching non-zero `OP_STATUS` reply returns `{:error, %Cordial.Error{reason: :afc_error, detail: status_reason(code)}}`, clears `pending`, and keeps the machine `:open` without emitting `:close`.
   - **Timeout semantics**: `:timeout` when idle is ignored; `:timeout` while a request is pending fails with `:timeout`, transitions to `:closed`, and emits `:close`.
   - **Closed-state rejection**: all requests in `:closed` phase reply `{:error, %Cordial.Error{reason: :closed}}` without emitting `:send`.

9. **`Machine.RemoteXPC`** (`laws/remote_xpc_laws_test.exs`, postlude `laws/postlude/remote_xpc/`)
   - **Handshake transitions**: `{:start, client_dict}` from `:idle` emits the HTTP/2 client preface, transitions to `:awaiting_settings`, and rejects duplicate `{:start, _}` in `:awaiting_settings` or `:awaiting_reply` with `{:reply, {:error, %Cordial.Error{reason: :invalid_state, detail: phase}}}` without closing; receiving server `SETTINGS` (both after `{:start, nil}` and server-first while `:idle`) acknowledges `SETTINGS`, emits the RemoteXPC init frames, and transitions to `:awaiting_reply` once `{:start, nil}` has been issued.
   - **Stream isolation**: streams 1 and 3 maintain independent XPC reassembly buffers (`xpc_buffer_1` and `xpc_buffer_3`). The Lean 4 theorems prove that after a partial header fragment (`1..23` bytes) arrives on stream 1 in `:awaiting_reply`, a subsequent 24-byte header-only control message or `1..23`-byte partial fragment on stream 3 drains or buffers independently in `xpc_buffer_3` while preserving `xpc_buffer_1 === frag1` unchanged (full multi-fragment dictionary completion and reverse stream interleaving are covered by ExUnit).
   - **Terminal errors & absorbing `:closed` state**: `GOAWAY` (any last stream ID / error code), `RST_STREAM` on streams 1 or 3 (while ignoring `RST_STREAM` on unrelated streams such as stream 5), `:closed`, and `{:error, err}` transition to `:closed` and emit `{:reply, {:error, err}}` + `:close`. Once `:closed`, `{:data, chunk}`, `:timeout`, `:closed`, and `{:error, err}` return `{closed, []}`, whereas `{:start, _}` returns `{closed, [{:reply, {:error, %Cordial.Error{reason: :closed}}}]}`.
   - **Timeout & `PING` ACK semantics**: `:timeout` is a no-op in `:idle` and `:closed`, and fails with `{:reply, {:error, %Cordial.Error{reason: :timeout}}}` + `:close` in `:awaiting_settings` and `:awaiting_reply`; non-ACK `PING` frames emit an immediate `PING ACK` echoing the exact 8-byte opaque payload while preserving phase, and `PING ACK` frames are ignored without emitting an ACK loop.

---

### Layer 2 — `GenServer` `server_law`s (Model-Checked & Inductive)

Test setup:
- `FakeTransport` registered with `dynamic &FakeTransport.send/3`, `dynamic &FakeTransport.upgrade_tls/3`, etc.
- `FakeDevicePeer` implemented as a `Lynx.Client` (or helper `GenServer`) using `choices do ... end` to nondeterministically reply, delay, fail TLS upgrade, or drop the socket (`:closed`) at arbitrary interleavings.
- `cutoff` only for unreachable production defaults (e.g. `Cordial.Transport.Socket`, `Logger`).

1. **`Server.Monitor` (`usbmuxd` `Listen` event broadcaster)**
   - Subscriptions are stored in a list of `{pid, tag, mon_ref}` (scoped by `{pid, tag}`, idempotent on duplicate `{pid, tag}`), delivering `{tag, {:attached, device}}` and `{tag, {:detached, device}}`.
   - `Cordial.Monitor` (Layer 3) starts `Server.Monitor` with `await_listen?: true`, completing the initial `Listen` `Result` handshake during `init/1` before arming active delivery. For reconnecting monitors, `Server.Monitor` also supports `connect_notify: {pid, ref}` via `handle_continue/2` so startup returns immediately without blocking the supervisor and delivers exactly one `{ref, :connected}` or `{ref, {:connect_error, err}}` notification (covered by `monitor_connect_notify_connected_once` and `monitor_connect_notify_error_once` in `laws/monitor_laws_test.exs`). `Server.Monitor` also retains the asynchronous `:starting` phase (`await_listen?: false`, default in Layer 2) for direct Layer 2 callers and `:starting`-phase interleaving laws (`laws/monitor_laws_test.exs`). Synchronous handshake laws exercise `await_listen?: true` with `timeout: :infinity` so `:erlang.monotonic_time/1` stays out of verified runs (`cutoff &:erlang.monotonic_time/1` excludes finite wall-clock deadlines).
   - **Bounded (`bound: [turns: 2, instances: 2]`)**: subscribers subscribe with a caller-supplied `tag`, receive `{tag, event}` notifications, unsubscribe by `tag`, or crash (`{:stop, :crashed, state}`). Verify `:ensures` that after all clients finish, no dead subscribers or monitors remain.
   - **Unbounded turns (`bound: [turns: :infinity, instances: 2]`) with `Lynx.Collector`**: verify subscriber set and device map stay consistent with the event history at every step forever, no notifications are sent for an unsubscribed `{pid, tag}`, and no deadlocks occur (bounding active tags per test client to keep state space finite).

2. **`Server.Syslog` (credit-based syslog relay worker)**
   - **Bounded (`bound: [turns: 2, instances: 1]`)**: consumer updates `:active` (`:once`, `n`, `false`, `true`), receives `{tag, {:syslog, entry}}` and `{tag, :passive}`, or crashes while `FakeDevicePeer` sends multi-entry chunks or closes the socket.
     - `:invariants`: never arms socket read while passive (`credit == 0` / `active == false`); delivered count never exceeds granted credit.
     - `:ensures`: consumer crash closes the transport and stops the server cleanly with no leaked monitors.

---

### Layer 3 — Thin I/O Shell (ExUnit + Integration Tests)

Not verified by Lynx; kept as small as possible and covered by standard tests:
- `Cordial.Application`: starts the empty internal `Cordial.Syslog.Supervisor` and `Cordial.RSD.Supervisor` (`DynamicSupervisor`s) for unlinked `:temporary` workers, plus an optional `Cordial.Monitor.Supervisor` when `config :cordial, :monitor` is enabled.
- `Cordial.RSD`, `Cordial.RSD.Service`, `Cordial.RSD.RemoteXPC`, `Cordial.RSD.Tunnel`, & `Transport.SmolNet`: Layer 3 scoped RSD handle (`open/1,2`, `with_tunnel/2,3`, `services/1`, `info/1`, `refresh/1,2`, `open_service/2,3`, `with_service/3,4`, `close/1,2`, `controlling_process/2`), typed service descriptor, synchronous caller-driven RemoteXPC discovery driver (carrying one absolute `Cordial.Deadline`), supervised CoreDeviceProxy L3 IPv6 tunnel worker (owning packet relay, directory cache, service lookup, and serialized FIFO refresh lease coordination), protocol/encryption mode enforcement and `*.shim.remote` `RSDCheckin` negotiation, and optional SmolNet transport seam. End-to-end ExUnit tests exercise mock `usbmuxd`, real TLS, two real `SmolNet` stacks, and `Cordial.AFC.from_channel/2` over `"com.apple.afc.shim.remote"` (plus `CORDIAL_WITHOUT_SMOLNET=1` cleanliness); physical-device hardware smoke testing is documented separately in `README.md`.
- `Cordial.Monitor.Supervisor` & `Cordial.Monitor.Coordinator`: Layer 3 opt-in reconnection supervision (`:rest_for_one` over a worker `DynamicSupervisor` hosting `Server.Monitor` and `Coordinator`, all visible to OTP hot-code-upgrade tooling), driving pure `Machine.Backoff` and reconciling `Machine.DeviceRegistry` across `usbmuxd` restarts.
- `Cordial.Lockdown`: the synchronous driver for `Machine.Lockdown`, with the `Cordial.Lockdown.Conn` and `Cordial.Session` values. It maps each transport outcome to a machine event and closes the socket on a timeout, transport failure or malformed frame.
- `Transport.Socket`: Unix domain socket connect (`/var/run/usbmuxd`), active-once flow control, `:ssl.connect/3` mid-stream upgrade, `:tcp`/`:ssl` message classification.
- `Transport.PairRecord`: PEM/DER decoding and TLS option assembly.
- `Cordial` / `Cordial.Channel` / `Cordial.AFC` / `Cordial.Diagnostics` / `Cordial.Syslog`: polymorphic `target` resolution, `StartService` → `Connect` tunnel → optional TLS upgrade, and service integration tests against a mock/real `usbmuxd`.

---

## 4. Lynx-Specific Implementation Rules to Follow From Day 1

1. **No cyclic module calls** — keep dependencies strictly one-way (`Types/Error` → `Wire` → `Machine` → `Server` → `App`).
2. **Pass collaborator PIDs in `init/1`** — avoid `Process.whereis/1` or `Registry` inside verified `GenServer`s (and keep `Cordial.Application` / `Cordial.Syslog.Supervisor` strictly in Layer 3).
3. **Avoid enumerating/sorting PID- or ref-keyed maps** — Lynx treats PID/ref ordering as opaque, so `Map.keys/1` or iterating ref-keyed maps breaks kernel evaluation and `turns: :infinity` closure search. Use lists/queues or integer/atom keys where enumeration is needed.
4. **Keep state & mailboxes bounded for `turns: :infinity`** — avoid unbounded incrementing counters or unthrottled casts in `server_law` scenarios (or prove unbounded invariants inductively via `bound: :infinity`).
5. **Timers**: use `Process.cancel_timer(ref, info: false)` (reading remaining elapsed time exhausts under closure search), and keep `System.monotonic_time/1` out of verified paths.
6. **Avoid heavy `Enum`/protocol dispatch in hot verified functions** — simple list recursion elaborates and model-checks much faster and avoids needing `cutoff_impls Enumerable, ...`.
7. **Mix configuration** (matching `pealist`):
   - Include `{:pealist, "~> 0.3.0"}` and `{:lynx, "~> 0.3.0", only: :laws}` in `deps/0`, and set `consolidate_protocols: Mix.env() not in [:test, :laws]`.
   - Pin `lean-toolchain` at the project root to `leanprover/lean4:v4.36.0` (matching Lynx's bundled toolchain).
   - Run laws via `mix test.laws` (`laws/*_laws_test.exs`), place Lean proof modules in Lake packages under `laws/postlude/<group>/` (with `lakefile.toml` + `lean-toolchain`), and refresh VS Code Lean 4 LSP builds via `mix laws.ide`.
