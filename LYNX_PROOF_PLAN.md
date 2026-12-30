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
│   └── buffer.ex                 # Incremental TCP chunk accumulator: feed(buf, chunk) -> {frames, rest}
│
├── machine/                      # Layer 1: Pure Sans-I/O state machines (Lynx `law`)
│   ├── device_registry.ex        # Pure fold over Attached/Detached events (returns removed Device on Detach)
│   ├── lockdown.ex               # QueryType -> Pair/StartSession -> TLS upgrade -> StartService -> StopSession
│   └── syslog.ex                 # Credit-based `:active` flow control (`true | false | :once | n`) + FIFO queue
│
├── transport.ex                  # Behaviour seam: connect/send/recv/setopts/upgrade_tls/close/handle_msg
├── codec.ex                      # Behaviour seam: framing + encode/decode (Pealist in prod, lightweight in server_law)
│
├── server/                       # Layer 2: GenServer orchestration (Lynx `server_law`)
│   ├── monitor.ex                # Long-lived usbmuxd `Listen` stream + `{pid, tag, mon_ref}` subscribers
│   ├── lockdown_conn.ex          # GenServer driving `Machine.Lockdown` with injected `transport` & `codec`
│   └── syslog.ex                 # GenServer driving `Machine.Syslog` with injected `transport` & consumer monitor
│
├── transport/                    # Layer 3: Thin I/O & crypto shell (ExUnit / integration tests)
│   ├── socket.ex                 # :gen_tcp ({:local, "/var/run/usbmuxd"}) + :ssl.connect upgrade
│   └── pair_record.ex            # PEM/DER certificate & key extraction for :ssl options
│
├── application.ex                # Layer 3: Starts only empty `Cordial.WorkerSupervisor` (DynamicSupervisor)
├── channel.ex                    # Layer 3: Transport-agnostic `{transport, sock}` wrapper + plist helpers
├── monitor.ex                    # Layer 3: Opt-in public wrapper for `Server.Monitor`
├── lockdown.ex                   # Layer 3: Lockdown setup and client (`open/2`, `start_link/1`, `await_ready/1`)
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
            pending: nil,     # {from, request_kind}
            queue: [],        # queued callers waiting while a request or TLS upgrade is in flight
            buffer: <<>>

  # Pure transition: step(state, event) -> {next_state, actions}
  # events:
  #   {:call, from, {:query_type}}
  #   {:call, from, {:start_session, pair_record}}
  #   {:call, from, {:start_service, service_name}}
  #   {:call, from, :stop_session}
  #   {:frame, decoded_msg}
  #   :tls_upgraded
  #   {:tls_failed, reason}
  #   :closed
  #
  # actions:
  #   {:send, message}
  #   {:upgrade_tls, pair_record}
  #   {:reply, from, result}
  #   :close
end
```

- Pass `pair_record` through `Machine.Lockdown` and `LockdownConn` as an **opaque term**; only `Transport.Socket` / `Transport.PairRecord` (Layer 3) parses PEM/DER keys for `:ssl`.
- Return `{:error, %Cordial.Error{reason: ..., detail: ...}}` directly from Layers 1 and 2 using only structured fields (atoms/small terms); keep human-readable string formatting strictly lazy inside `Cordial.Error.message/1` so verified layers never pull in `Inspect`/`String.Chars` protocol dispatch.

#### B. Normalized `Transport` Behaviour
Normalizes `:gen_tcp` and `:ssl` socket messages into uniform events so `LockdownConn` and `FakeTransport` share identical message handling:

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
1. Call `LockdownConn.start_service(conn, service_name)` → `{:ok, %{port: port, ssl?: ssl?}}`.
2. Open a new `usbmuxd` connection and send `Connect` (byte-swapped `port`); a `Result` of `0` leaves the socket as the tunnel.
3. If `ssl? == true`, call `transport.upgrade_tls(sock, pair_record, timeout)`.
4. Wrap `{transport, sock}` in `%Cordial.Channel{}` and hand it to the caller or service client (including `Diagnostics`, `Syslog`, and future `CoreDeviceProxy` / RSD tunnels).

The server laws exercise `LockdownConn` with modeled socket attachment. In production `Cordial.Lockdown` opens the socket and receives usbmuxd replies, then delegates protocol callbacks in the same GenServer. ExUnit covers that transition, owner and opener exits, socket ownership and real deadlines.

---

## 3. Proof Plan by Layer

### Layer 1 — Pure `law`s (Kernel-Checked, Symbolic Over All Inputs)

Keep pure laws in their own `laws` blocks (separate from concurrent/server laws) so the shared anonymous-function table never pulls them out of the `pure` embedding level.

1. **`Wire.MuxFrame`, `Wire.LengthFrame`, `Wire.NullFrame`, & `Wire.Buffer`**
   - **Port byte-swap (`htons`) involution**: `swap16(swap16(p)) === p` for `0 <= p <= 65535`, and output bounds `0 <= swap16(p) <= 65535`.
   - **Header / frame roundtrip**: `decode(encode(frame)) === {:ok, frame}` for valid headers/payloads (leveraging `Pealist`).
   - **Framing totality**: `Buffer.feed/2` returns cleanly (never raises) on arbitrary binary input (including malformed length prefixes / oversized frames).
   - **TCP fragmentation invariance**: feeding `a <> b` into `Buffer.feed/2` (and `Wire.NullFrame`) yields the exact same extracted frames and remaining buffer as feeding `a` then `b`, for all binaries `a` and `b`.

2. **`Machine.DeviceRegistry`**
   - `Detached` always removes the device ID from the registry and returns the removed `%Cordial.Device{}` when present.
   - `Attached` followed by lookup returns the device.
   - Duplicate `Attached` / unknown `Detached` never corrupts or crashes registry state.

3. **`Machine.Lockdown`**
   - **No cleartext after SSL required**: when `StartSession` response has `EnableSessionSSL: true`, the machine enters `:upgrading_tls` and never emits `{:send, _}` until `:tls_upgraded` is processed.
   - **Authentication gating**: `{:start_service, _}` (and other privileged calls) in `:connected` or `:upgrading_tls` never emits a `StartService` wire frame.
   - **No orphaned callers on failure/close**: handling `:closed` or `{:tls_failed, _}` emits `{:reply, from, {:error, %Cordial.Error{}}}` for `pending` and every caller in `queue`, leaving `pending == nil` and `queue == []`.
   - **Session ID invariant**: `phase == :session_active` implies `session_id != nil`, and `StopSession` always sends that exact `session_id`.
   - **Queue/pending invariant**: `pending == nil` implies `queue == []`.

4. **`Machine.Syslog`**
   - **Credit conservation**: under `active: :once`, emits at most 1 `{:deliver, entry}`; under integer `active: n`, emits at most `n` entries and emits `:passive` exactly when credit reaches `0`.
   - **Backpressure invariant**: never emits `:pull_socket` while `active == false` or integer `credit == 0`, nor when the parsed-entry queue is non-empty.
   - **FIFO preservation across chunks**: entries buffered from an earlier multi-entry chunk are delivered in exact arrival order when credit is replenished.
   - **Clean termination**: `:closed` or `{:error, err}` notifies the consumer and transitions cleanly to `:closed`.

---

### Layer 2 — `GenServer` `server_law`s (Model-Checked & Inductive)

Test setup:
- `FakeTransport` registered with `dynamic &FakeTransport.send/3`, `dynamic &FakeTransport.upgrade_tls/3`, etc.
- `FakeDevicePeer` implemented as a `Lynx.Client` (or helper `GenServer`) using `choices do ... end` to nondeterministically reply, delay, fail TLS upgrade, or drop the socket (`:closed`) at arbitrary interleavings.
- `cutoff` only for unreachable production defaults (e.g. `Cordial.Transport.Socket`, `Logger`).

1. **`Server.Monitor` (`usbmuxd` `Listen` event broadcaster)**
   - Subscriptions are stored in a list of `{pid, tag, mon_ref}` (scoped by `{pid, tag}`, idempotent on duplicate `{pid, tag}`), delivering `{tag, {:attached, device}}` and `{tag, {:detached, device}}`.
   - **Bounded (`bound: [turns: 2, instances: 2]`)**: subscribers subscribe with a caller-supplied `tag`, receive `{tag, event}` notifications, unsubscribe by `tag`, or crash (`{:stop, :crashed, state}`). Verify `:ensures` that after all clients finish, no dead subscribers or monitors remain.
   - **Unbounded turns (`bound: [turns: :infinity, instances: 2]`) with `Lynx.Collector`**: verify subscriber set and device map stay consistent with the event history at every step forever, no notifications are sent for an unsubscribed `{pid, tag}`, and no deadlocks occur (bounding active tags per test client to keep state space finite).

2. **`Server.LockdownConn`**
   - **Deadline boundary**. The finite-budget server law injects a timer and transport. It checks that a request expiring before a write leaves the connection usable, then a send with a positive remaining budget times out and drains the connection. The machine law checks rollback for StartSession, StopSession and QueryType. ExUnit exercises actual mailbox delay, absolute timers, queue draining, late writes and TLS expiry.
   - The other server laws use `:infinity`. The unbounded proof includes an empty timer list in its invariant and makes no claim about finite callers. Only the caller's real clock read in `RequestTimer.deadline/1` is cut off. The finite law sends the server a relative budget directly, so no law client reaches that clock read.
   - **Bounded (`bound: [turns: 2, instances: 2]`)**: multiple clients concurrently call `start_session`, `start_service`, `stop_session`, or crash mid-call while `FakeDevicePeer` may drop the socket or fail TLS at any step.
     - `:invariants`: `phase == :session_active` ⇒ `session_id != nil`; `pending == nil` ⇒ `queue == []`; no pending send while `phase == :upgrading_tls`.
     - `:ensures`: every run settles with no hung callers, no leaked monitors, and no server crash.
     - `:reaches`: verify both happy-path (`:session_active` + `start_service` succeeds) and failure-path (TLS failure / peer disconnect cleanly fails queued callers) are genuinely reachable so invariants aren't vacuous.
   - **Unbounded (`bound: :infinity`)**: prove inductively via `Lynx.Servers.invariably_of_receives` that `LockdownConn`'s core state invariants hold for *any* number of clients, turns, and call depth, fully checked by Lean's kernel.

3. **`Server.Syslog` (credit-based syslog relay worker)**
   - **Bounded (`bound: [turns: 2, instances: 1]`)**: consumer updates `:active` (`:once`, `n`, `false`, `true`), receives `{tag, {:syslog, entry}}` and `{tag, :passive}`, or crashes while `FakeDevicePeer` sends multi-entry chunks or closes the socket.
     - `:invariants`: never arms socket read while passive (`credit == 0` / `active == false`); delivered count never exceeds granted credit.
     - `:ensures`: consumer crash closes the transport and stops the server cleanly with no leaked monitors.

---

### Layer 3 — Thin I/O Shell (ExUnit + Integration Tests)

Not verified by Lynx; kept as small as possible and covered by standard tests:
- `Cordial.Application`: starts only the empty `Cordial.WorkerSupervisor` (`DynamicSupervisor`) for unlinked `:temporary` workers (`Cordial.Syslog.open/3`, `Cordial.Lockdown.open/2`, and future `Cordial.RSD.open/2`).
- `Transport.Socket`: Unix domain socket connect (`/var/run/usbmuxd`), active-once flow control, `:ssl.connect/3` mid-stream upgrade, `:tcp`/`:ssl` message classification.
- `Transport.PairRecord`: PEM/DER decoding and TLS option assembly.
- `Cordial` / `Cordial.Channel` / `Cordial.Diagnostics` / `Cordial.Syslog`: polymorphic `target` resolution, `StartService` → `Connect` tunnel → optional TLS upgrade, and service integration tests against a mock/real `usbmuxd`.

---

## 4. Lynx-Specific Implementation Rules to Follow From Day 1

1. **No cyclic module calls** — keep dependencies strictly one-way (`Types/Error` → `Wire` → `Machine` → `Server` → `App`).
2. **Pass collaborator PIDs in `init/1`** — avoid `Process.whereis/1` or `Registry` inside verified `GenServer`s (and keep `Cordial.Application` / `WorkerSupervisor` strictly in Layer 3).
3. **Avoid enumerating/sorting PID- or ref-keyed maps** — Lynx treats PID/ref ordering as opaque, so `Map.keys/1` or iterating ref-keyed maps breaks kernel evaluation and `turns: :infinity` closure search. Use lists/queues or integer/atom keys where enumeration is needed.
4. **Keep state & mailboxes bounded for `turns: :infinity`** — avoid unbounded incrementing counters or unthrottled casts in `server_law` scenarios (or prove unbounded invariants inductively via `bound: :infinity`).
5. **Timers**: use `Process.cancel_timer(ref, info: false)` (reading remaining elapsed time exhausts under closure search), and keep `System.monotonic_time/1` out of verified paths.
6. **Avoid heavy `Enum`/protocol dispatch in hot verified functions** — simple list recursion elaborates and model-checks much faster and avoids needing `cutoff_impls Enumerable, ...`.
7. **Mix configuration** (matching `pealist`):
   - Include `{:pealist, "~> 0.3.0"}` and `{:lynx, "~> 0.3.0", only: :laws}` in `deps/0`, and set `consolidate_protocols: Mix.env() not in [:test, :laws]`.
   - Pin `lean-toolchain` at the project root to `leanprover/lean4:v4.36.0` (matching Lynx's bundled toolchain).
   - Run laws via `mix test.laws` (`laws/*_laws_test.exs`), place Lean proof modules in Lake packages under `laws/postlude/<group>/` (with `lakefile.toml` + `lean-toolchain`), and refresh VS Code Lean 4 LSP builds via `mix laws.ide`.
