# Cordial — Top-Level API Design

This document defines the public Elixir/OTP API for **Cordial** (v1 scope and extension path) and how it maps onto the Lynx-verified layered architecture in [LYNX_PROOF_PLAN.md](./LYNX_PROOF_PLAN.md).

---

## 1. Design Principles

1. **Strictly Acyclic Layers (Lynx-Friendly)**
   Dependencies flow strictly downward:
   `Types/Error (Layer 0)` → `Wire (Layer 1)` → `Machine (Layer 1)` → `Server (Layer 2)` → `Public API & Transport (Layer 3)`.
   All polymorphic target resolution, default socket wiring, and supervision live in Layer 3 so Layers 1 and 2 remain clean for Lean 4 verification via Lynx.

2. **No Unsolicited Background I/O on Boot**
   - `Cordial.Monitor` (which holds a persistent socket to `usbmuxd`) is **opt-in**: by default `config :cordial, :monitor, false` starts no monitor and performs no I/O on startup. Applications can either opt in via `config :cordial, :monitor, true` (or a keyword list of options) to start a reconnecting `Cordial.Monitor.Supervisor` under `Cordial.Supervisor`, or add `{Cordial.Monitor, ...}` to their own supervision tree via `child_spec/1` (or one-shot `start_link/1`).
   - `Cordial.Application` always starts empty internal `DynamicSupervisor`s (`Cordial.Syslog.Supervisor` and `Cordial.RSD.Supervisor`) doing no I/O on startup, plus an optional `Cordial.Monitor.Supervisor` when `:monitor` is configured. Dynamically opened syslog workers (`Cordial.Syslog.open/3`, `Cordial.Syslog.stream/2`, and `Cordial.Syslog.with_stream/3`) and RSD tunnel workers (`Cordial.RSD.open/2` and `Cordial.RSD.with_tunnel/3`) run under their internal supervisors with `restart: :temporary`, unlinked from the consumer and monitoring their owning/consumer process so they stop automatically when it exits. Opening a worker when `:cordial` is not started closes setup resources and exits with `:noproc`; stopping `:cordial` terminates running syslog and RSD workers (and any application-configured monitor), closes their device sockets/stacks, and notifies push consumers / monitor subscribers with `{tag, :closed}`. The internal supervisor layout is an implementation detail; callers depend on the lifetime contract rather than supervisor names.

3. **One Structured Error Type End-to-End**
   Fallible request/response functions return `{:ok, value}` or `{:error, %Cordial.Error{}}` (or `:ok | {:error, %Cordial.Error{}}`). `%Cordial.Error{}` is constructed directly in Layers 1 and 2 with structured fields only (`:reason`, `:detail`), and human-readable formatting happens lazily in `Exception.message/1` — no translation layer and no protocol dispatch in verified paths.

4. **Polymorphic Targets at the Top Level**
   High-level helpers accept any of:
   - `%Cordial.Device{}` — avoids an extra `ListDevices` round-trip
   - `udid :: String.t()` — resolved via `usbmuxd`
   - `session :: Cordial.Session.t()` — an authenticated `lockdownd` session, left open

   When given a `%Cordial.Device{}` or `udid`, one-shot helpers open and cleanly tear down an ephemeral session automatically.

5. **Extensible to All iOS Services & iOS 17.4+ RSD Tunnels**
   The core `usbmuxd` + `lockdownd` foundation, raw TCP tunneling, generic service opening, `Cordial.Diagnostics`, `Cordial.Syslog`, read-only `Cordial.AFC`, and iOS 17.4+ `Cordial.RSD` tunnels share the same `Channel`, `Error`, and per-service internal `DynamicSupervisor` abstractions so additional `lockdownd` and RemoteXPC services drop in cleanly without breaking changes.

---

### Resource ownership and lifetime

Cordial exposes three lifetime models across its public API:

| Resource / entry point | Supervision & lifetime |
| --- | --- |
| Values (`Cordial.Lockdown.Conn`, `Cordial.Session`, `Cordial.Channel`) and `with_*` helpers | Caller-owned passive sockets with no worker process. `with_session/3`, `with_service/4` and `Cordial.Lockdown.with_connection/3` release resources acquired for the callback on return or exit (`with_service/4` leaves a borrowed `Cordial.Session` open). Transfer ownership with `controlling_process/2`. |
| `Cordial.Syslog.open/3`, `Cordial.Syslog.stream/2`, and `Cordial.Syslog.with_stream/3` | Unlinked `restart: :temporary` workers under `:cordial`'s internal supervision tree (`Cordial.Syslog.Supervisor`). Opening a worker without `:cordial` running closes the channel and exits with `:noproc`. Each worker monitors its consumer (`:into` for `open/3`, defaulting to `self()`; the caller for `stream/2` and `with_stream/3`) and stops automatically when that consumer exits. Stopping `:cordial` terminates workers, closes their sockets, and sends `{tag, :closed}` to push consumers (ending pull streams cleanly). `with_stream/3` closes the stream in an `after` block when the callback returns or exits. |
| `Cordial.RSD` (`open/1,2`, `with_tunnel/2,3`, `open_service/2,3`, `with_service/3,4`) | Opaque node-local handle backed by an unlinked `restart: :temporary` tunnel worker under `:cordial`'s internal supervision tree (`Cordial.RSD.Supervisor`). Monitors its owning process (transferable via `Cordial.RSD.controlling_process/2`); exits with `:noproc` if `:cordial` is not started. `with_tunnel/2,3` closes the tunnel on return or exit; a borrowed `Cordial.Session` stays open. `open_service/2,3` and `with_service/3,4` return passive caller-owned `%Cordial.Channel{}` values whose closure leaves the tunnel open; closing the tunnel, owner exit, device unplug, or stopping `:cordial` tears down the userspace stack and closes live service channels. |
| `Cordial.Monitor` (`config :cordial, :monitor`, `child_spec/1`, `start_link/1`, `Cordial.Monitor.Supervisor`) | Opt-in caller-supervised or application-configured hotplug monitor. One-shot (`reconnect: false`) supervises `Cordial.Server.Monitor`; reconnecting (`reconnect: true \| keyword()`) runs `Cordial.Monitor.Supervisor` (`:rest_for_one`) over a worker `DynamicSupervisor` (holding 0-or-1 `:temporary` `Cordial.Server.Monitor`) and `Cordial.Monitor.Coordinator` (`restart: :transient`, registered under `:name`). |

Cordial is node-local. Use device attachments, connections, sessions,
channels and service workers on the BEAM node that created them.
Serialisation and cross-node reuse are unsupported. Cordial cannot detect
every transferred resource. An attachment ID is meaningful only to the
daemon that issued it.

Use a UDID for fresh discovery, for example
`Cordial.device(udid, endpoint: {:tcp, host, port})`. The daemon can run on
a remote host. Keep discovery, authentication, service negotiation and
tunnel use on one BEAM node.

A `Cordial.Lockdown.Conn`, a `Cordial.Session` and a `Cordial.Channel` are
values that wrap a passive socket. The process that opened one owns the
socket, and the socket closes when that process exits. Hand one over with
the matching `controlling_process/2`.

A Lockdown request writes one frame and reads one reply in the calling
process. Issue requests on a value from one process at a time. Functions
that take a session as their target, such as `Cordial.open_service/3`,
`Cordial.Diagnostics.restart/2` and `Cordial.Syslog.open/3`, issue a
`StartService` request on it, so the same rule applies to them.

### Connections and sessions as values

`lockdownd` serves two phases on one socket. Cordial gives each phase its
own type, and no process runs behind either.

```elixir
{:ok, conn} = Cordial.Lockdown.connect(udid)
{:ok, session} = Cordial.Lockdown.start_session(conn)
{:ok, channel} = Cordial.open_service(session, "com.apple.afc")
:ok = Cordial.Lockdown.stop_session(session)
```

- `Cordial.Lockdown.Conn` is an unauthenticated connection for inspection
  and pairing. It holds no credentials.
- `Cordial.Session` is an authenticated session. It adds `StartService` and
  `StopSession`. It keeps the pair record it authenticated with, for TLS on
  service channels, and never prints it.

The type says whether a request is allowed, so there is no phase to query.
`start_service/3` and `stop_session/2` return a `:not_authenticated` error
for a `Conn`. A PID or a registered name raises `ArgumentError`.

There is no worker to supervise, name or monitor. To keep a session for a
long time, hold it in the state of one of your own processes and let that
process own the socket.

#### Rules

- **A successful `start_session/2` consumes the connection.** The socket
  now belongs to the returned session, so stop using the `Conn`. Cordial
  does not detect a stale `Conn`, and a request on one can corrupt the
  session's stream. A rejected `StartSession` leaves the `Conn` usable, so
  the caller can pair and try again.
- **A device error leaves the value usable.** `lockdownd` answered, so the
  stream is still in step. An unexpected reply is treated the same way.
- **A timeout, transport failure or malformed frame closes the socket.**
  A late reply must never answer the next request. Bytes that are already
  waiting when a request starts close it too, with an `:invalid_frame`
  error, because nobody asked for them. Later requests on any copy of the
  value return a `:closed` error. A request whose timeout
  expires before anything is written is the exception: it returns a
  `:timeout` error and leaves the value usable.
- **`stop_session/2` always closes the socket**, with or without TLS and
  whatever the device replies. `close/1` closes it without sending
  anything. To authenticate again, connect again. One connection therefore
  carries at most one session, which is why a session needs no generation
  to tell it apart from a later one.
- **Values do not survive a hot code upgrade.** A value created by an
  older version of the code is not guaranteed to work with a newer one.
  Close sessions before upgrading and open new ones afterwards.

A check that rejects a stale `Conn` is deferred. It can be added later
without changing any signature.

#### Scoped use

`Cordial.Lockdown.with_connection/3` runs a callback with a fresh `Conn`
and closes it afterwards. `Cordial.with_session/3` connects, authenticates,
runs a callback with the `Session`, sends a best-effort `StopSession` and
closes the socket. Both accept only a device or UDID. A copy of the value
kept beyond the callback is closed. A session started inside
`with_connection/3` has taken over the socket and belongs to the callback,
which ends it with `stop_session/2` or `close/1`.

## 2. Core Types (`Layer 0`)

### `Cordial.Error`

```elixir
defmodule Cordial.Error do
  @type t :: %__MODULE__{
          reason: atom(),
          detail: term()
        }

  defexception [:reason, :detail]
end
```

Typical reasons include:
- `:usbmux_error` — `detail` is the `usbmuxd` error code/atom (e.g. `:connection_refused`, `:bad_device`, `:bad_command`)
- `:lockdown_error` — `detail` is the `lockdownd` error string (e.g. `"PasswordProtected"`, `"PairingDialogResponsePending"`, `"InvalidService"`)
- `:diagnostics_error` — `detail` is the non-`"Success"` `diagnostics_relay` status string (e.g. `"MobileGestaltDeprecated"`)
- `:afc_error` — `detail` is the mapped `afc_error_t` reason atom (e.g. `:object_not_found`, `:perm_denied`) or `{:code, n}`
- `:tunnel_error` — `CoreDeviceProxy` / `CDTunnel` / `SmolNet` tunnel bring-up or stack failure (e.g. `:smolnet_unavailable`, `:smolnet_not_started`, `{:invalid_rsd_port, port}`, `{:smolnet_start_failed, reason}`)
- `:xpc_error` — RemoteXPC / HTTP/2 protocol error during RSD discovery (e.g. `{:goaway, ...}`, `{:rst_stream, ...}`)
- `:rsd_error` — RSD catalogue or shim check-in error (e.g. `{:missing_services_catalogue, other}`, `{:checkin_failed, reason}`)
- `:service_not_found` — `detail` is the service name absent from the live RSD tunnel's current directory
- `:unsupported_service` — advertised RSD service requires an unsupported mode (`{:remote_xpc, name}`, `{:encryption_required, name, key}`, `{:unsupported_transport, name, key}`, `{:unsupported_protocol, name, key}`, `{:unsupported_negotiation, name, key}`, or `{:unsupported_property, name, key}`)
- `:max_bytes_exceeded` — `detail` is the configured byte limit exceeded by a bounded read (e.g. `Cordial.AFC.read_file/3`)
- `:device_not_found` — `detail` is the requested UDID or device ID
- `:pair_record_not_found` — `detail` is the UDID
- `:invalid_udid` — missing or unusable device UDID for pair record lookup
- `:invalid_pair_record` — malformed pair record or missing required fields
- `:invalid_option` — missing required option (e.g. `:pair_record` for `Lockdown.pair/2`)
- `:tls_failed` — `detail` is the underlying `:ssl` reason
- `:not_authenticated` — attempted a privileged call (e.g. `StartService`) before `StartSession`
- `:invalid_state` — operation not valid in the current machine phase, for example `:session_active` when `start_session/2` is given a session
- `:invalid_frame` — malformed wire header or plist payload
- `:transport_error` — `detail` is the socket error reason
- `:closed` — peer or local socket closed
- `:timeout` — operation or deadline budget expired
- `:already_started` — a named worker under `:cordial`'s supervision tree is already registered (`detail` is the existing PID)
- `:disconnected` — a reconnecting `Cordial.Monitor` is currently reconnecting to `usbmuxd` (`detail` is the last connectivity error or `nil`)
- `:reconnect_exhausted` — a reconnecting `Cordial.Monitor` exhausted its finite `:max_attempts` budget (`detail` is the last connectivity error)

`{:error, %Cordial.Error{}}` is for conditions the caller cannot rule out in
advance. Misuse is a programming error. Invalid positional arguments can
raise `FunctionClauseError` or `ArgumentError`. Unknown option keys, malformed
keyword lists and invalid option values raise `ArgumentError` before I/O.
Validation messages omit option values.

### `Cordial.Device`

```elixir
defmodule Cordial.Device do
  @type connection_type :: :usb | :network | String.t() | nil
  @type origin :: %{endpoint: term(), transport: module()}

  @type t :: %__MODULE__{
          id: non_neg_integer(),
          origin: origin() | nil,
          udid: String.t() | nil,
          connection_type: connection_type(),
          product_id: non_neg_integer() | nil,
          location_id: non_neg_integer() | nil,
          network_address: binary() | nil
        }

  defstruct [:id, :origin, :udid, :connection_type, :product_id, :location_id, :network_address]

  @spec parse_network_address(t() | binary() | nil) ::
          {:ok, :socket.sockaddr_in() | :socket.sockaddr_in6()} | :error
end
```

`parse_network_address/1` decodes raw `usbmuxd` `NetworkAddress`
(`struct sockaddr_storage`) bytes from a `%Cordial.Device{}`, a raw binary, or
`nil` into an OTP `:socket.sockaddr_in()` or `:socket.sockaddr_in6()` map. It
supports exact-length and padded BSD/macOS and Linux/Windows `AF_INET` and
`AF_INET6` layouts. For `nil`, truncated binaries, wrong BSD `sa_len` values,
or unrecognized address families, it returns bare `:error` rather than
`{:error, %Cordial.Error{}}` so `Cordial.Device` stays at Layer 0 with
`deps: []` and does not depend on `Cordial.Error`. Invalid argument types,
including non-byte-aligned bitstrings, raise `FunctionClauseError`.

A discovered device represents one attachment. Discovery and Monitor snapshots
and events retain its endpoint and transport. Passing the
device to a connection or service reuses that endpoint and transport without
another lookup. Conflicting overrides raise before connecting.

Hand-built devices with no origin still use explicit options or local defaults.
After a detach or daemon restart, look up the UDID again on the intended
endpoint because the numeric device ID may now refer to another phone.

### Shared Option Conventions

Each operation accepts only its documented options. For duplicate keys the
first value wins. A session supplies its own route, so an operation given
one accepts only a timeout and a matching endpoint or transport. Opening a
service can also supply a pair record for channel TLS and defaults to the
record the session authenticated with. Syslog worker options apply
independently of the session.

Common options where supported:

- `endpoint:` — `usbmuxd` endpoint, defaults to `{:local, "/var/run/usbmuxd"}` or accepts `{:tcp, host, port}`
- `pair_record:` — explicit pair record map/struct override (defaults to reading via `usbmuxd`)
- `timeout:` — operation timeout in milliseconds or `:infinity`

---

## 3. Top-Level Facade (`Cordial`)

Stateless one-shot operations and tunnel entrypoints (require no supervised `Monitor` process):

```elixir
@type target :: Cordial.Device.t() | String.t() | Cordial.Session.t()

# Discovery & usbmuxd metadata
@spec devices(keyword()) :: {:ok, [Cordial.Device.t()]} | {:error, Cordial.Error.t()}
@spec device(String.t(), keyword()) :: {:ok, Cordial.Device.t()} | {:error, Cordial.Error.t()}
@spec read_buid(keyword()) :: {:ok, String.t()} | {:error, Cordial.Error.t()}
@spec read_pair_record(String.t(), keyword()) :: {:ok, map()} | {:error, Cordial.Error.t()}

# Connect, authenticate and pass the session to the callback. On exit, attempt
# StopSession within the remaining budget (at most 2 seconds) and close the socket.
@spec with_session(Cordial.Device.t() | String.t(), (Cordial.Session.t() -> result)) ::
        result | {:error, Cordial.Error.t()}
        when result: term()
@spec with_session(Cordial.Device.t() | String.t(), keyword(), (Cordial.Session.t() -> result)) ::
        result | {:error, Cordial.Error.t()}
        when result: term()

# Raw TCP port forwarding over usbmuxd `Connect` (e.g. WebDriverAgent, SSH, custom port)
@spec connect(Cordial.Device.t() | String.t(), :inet.port_number(), keyword()) ::
        {:ok, Cordial.Channel.t()} | {:error, Cordial.Error.t()}

# Open any named lockdownd service: StartService -> usbmuxd Connect -> optional TLS upgrade.
# Works for built-in services, third-party services, and future CoreDeviceProxy (iOS 17.4+).
@spec open_service(target(), String.t(), keyword()) ::
        {:ok, Cordial.Channel.t()} | {:error, Cordial.Error.t()}

# Scope a service channel to a callback. The timeout covers setup only.
# Close the channel on return, raise, throw or exit. A session target stays open.
@spec with_service(target(), String.t(), (Cordial.Channel.t() -> result)) ::
        result | {:error, Cordial.Error.t()} when result: term()
@spec with_service(target(), String.t(), keyword(), (Cordial.Channel.t() -> result)) ::
        result | {:error, Cordial.Error.t()} when result: term()
```

---

## 4. Hotplug Monitor (`Cordial.Monitor`)

Opt-in hotplug monitor wrapping `Cordial.Server.Monitor` (one-shot by default) or `Cordial.Monitor.Supervisor` (when `:reconnect` is enabled), maintaining a long-lived `usbmuxd` `Listen` stream and broadcasting attach/detach events to subscribers.

```elixir
# Option A: Opt-in application config (defaults name: Cordial.Monitor, reconnect: [retry_initial?: true])
config :cordial, :monitor, true

# Option B: Add to caller's supervision tree
children = [
  {Cordial.Monitor, name: MyApp.DeviceMonitor},
  {Cordial.Monitor, name: MyApp.ReconnectingMonitor, reconnect: true}
]

@spec start_link(keyword()) :: GenServer.on_start()
@spec devices() :: {:ok, [Cordial.Device.t()]} | {:error, Cordial.Error.t()}
@spec devices(GenServer.server(), keyword() | timeout()) ::
        {:ok, [Cordial.Device.t()]} | {:error, Cordial.Error.t()}

# Atomically returns the current device list and registers the caller under `tag`.
# Subscriptions are scoped by `{caller_pid, tag}` and idempotent for duplicate `{pid, tag}`.
@spec subscribe(term()) :: {:ok, [Cordial.Device.t()]} | {:error, Cordial.Error.t()}
@spec subscribe(GenServer.server(), term(), keyword() | timeout()) ::
        {:ok, [Cordial.Device.t()]} | {:error, Cordial.Error.t()}

@spec unsubscribe(term()) :: :ok
@spec unsubscribe(GenServer.server(), term(), keyword() | timeout()) :: :ok
@spec stop(GenServer.server(), timeout()) :: :ok
```

### Notifications Delivered to Subscriber

The caller supplies `tag` (typically a `reference()`, though any Erlang term is valid):

```elixir
{tag, {:attached, %Cordial.Device{}}}
{tag, {:detached, %Cordial.Device{}}}
{tag, {:disconnected, %Cordial.Error{}}} # reconnect enabled: entered :reconnecting (once per outage)
{tag, :reconnected}                      # reconnect enabled: fresh Listen Result 0 succeeded
{tag, :closed}                           # one-shot stream closed, deliberate stop, or supervisor shutdown
{tag, {:error, %Cordial.Error{}}}        # terminal error (:usbmux_error, :invalid_frame, :reconnect_exhausted, etc.)
```

- **One-shot mode (`reconnect: false`, default):**
  - `Cordial.Monitor.start_link/1` (including when started via `child_spec/1`) waits for `usbmuxd`'s initial `Listen` `Result` acknowledgement (bounded by `:timeout`, default `5_000` ms) before reporting `{:ok, pid}`. If `usbmuxd` rejects `Listen`, closes early, sends a malformed response, or times out, `init/1` stops with `%Cordial.Error{}` (preserving `:usbmux_error` and its detail) — returning `{:error, %Cordial.Error{}}` to supervisors and exit-trapping callers, or exiting a non-trapping linked caller with `%Cordial.Error{}` (matching connect failures; if a custom transport ignores its timeout and OTP's `start_link/3` fallback timer fires, `{:error, %Cordial.Error{reason: :timeout}}` is returned directly).
  - `Cordial.Monitor.child_spec/1` enables `stop_on_close?: true` and `trap_exit?: true` with `restart: :transient`. Direct `start_link/1` defaults `stop_on_close?: false` and `trap_exit?: false`, and rejects `reconnect:` enabled with `ArgumentError`.
- **Reconnecting mode (`reconnect: true | keyword()`):**
  - `Cordial.Monitor.child_spec/1` delegates to `Cordial.Monitor.Supervisor` (`:rest_for_one` over an ETS-registered worker `DynamicSupervisor` holding 0-or-1 `:temporary` `Cordial.Server.Monitor` and `Cordial.Monitor.Coordinator` with `restart: :transient`, registered under `:name` defaulting to `Cordial.Monitor`). Both supervisors and `GenServer`s are visible via `Supervisor.which_children/1` / `DynamicSupervisor.which_children/1` for OTP hot-code-upgrade tooling, the coordinator holds no reference to and never calls its own parent supervisor, and orderly shutdown always stops the coordinator before the worker supervisor. `Cordial.Monitor.Supervisor.start_link/1` returns `{:ok, supervisor_pid}`; callers address the monitor via its registered `:name` (defaulting to `Cordial.Monitor`), not the supervisor PID.
  - Options under `:reconnect`: `:initial_delay` (`1..4_294_967_295`, default `200`), `:max_delay` (`initial_delay..4_294_967_295`, default `10_000`), `:jitter` (default `0.25` in `0.0..1.0`), `:max_attempts` (default `:infinity`), `:retry_initial?` (default `false`; defaults to `true` when configured via `config :cordial, :monitor`).
  - Retryable errors (`:closed`, `:transport_error`, `:timeout`) transition `:listening -> :reconnecting`, delivering `{tag, {:disconnected, err}}` once per outage and clearing the device registry without synthetic `:detached` events. While `:reconnecting`, `devices/1,2` returns `{:error, %Cordial.Error{reason: :disconnected, detail: last_error}}` (with `detail: nil` before the first failed attempt under `retry_initial?: true` or immediately after a coordinator restart), new `subscribe/2,3` calls return `{:ok, []}` and immediately send `{tag, {:disconnected, err}}` (where `err` is `last_error`, or `%Cordial.Error{reason: :disconnected}` before any failed attempt), and `unsubscribe/2,3` / subscriber `:DOWN` are processed immediately.
  - When a fresh `Listen` `Result: 0` succeeds, backoff resets and subscribers receive `{tag, :reconnected}` followed immediately by `{tag, {:attached, %Cordial.Device{}}}` for each coalesced device (sorted by `id`) and all subsequent `Attached`/`Detached` frames. Does not assume `Listen` `Result: 0` marks end-of-snapshot.
  - Non-retryable errors (`:usbmux_error`, `:invalid_frame`, `:invalid_option`, `:invalid_state`) and exhausted `:max_attempts` (`:reconnect_exhausted`) log an error, deliver `{tag, {:error, err}}` once, demonitor all subscribers, and honor `:stop_on_close?`. Deliberate `stop/1,2` or supervisor shutdown delivers `{tag, :closed}` once and cancels pending retry timers without logging an error. If the internal worker supervisor crashes, `:rest_for_one` shuts down the coordinator cleanly (delivering `{tag, :closed}` to active subscribers) before restarting both children and reconnecting. After a terminal stop (`stop_on_close?: true`) or deliberate `stop/1,2`, recover by calling `Supervisor.terminate_child/2` followed by `Supervisor.restart_child/2` on the parent supervisor using the monitor's child ID (`:name`, defaulting to `Cordial.Monitor`).
- `Cordial.Monitor` monitors every subscribed process and automatically removes its subscriptions if it exits. Because `Machine.DeviceRegistry` retains the `%Cordial.Device{}` record by `id`, detach notifications deliver the full `%Cordial.Device{}` struct (including `:udid`).

---

## 5. Lockdown Connections and Sessions (`Cordial.Lockdown`)

`Cordial.Lockdown` is a synchronous client for `lockdownd`. It drives the
pure `Cordial.Machine.Lockdown` in the calling process, one request and one
reply at a time, over a passive socket. See "Connections and sessions as
values" in section 1 for the model and its rules.

```elixir
@type target :: Cordial.Lockdown.Conn.t() | Cordial.Session.t()

@spec connect(Cordial.Device.t() | String.t(), keyword()) ::
        {:ok, Cordial.Lockdown.Conn.t()} | {:error, Cordial.Error.t()}

@spec with_connection(Cordial.Device.t() | String.t(), (Cordial.Lockdown.Conn.t() -> result)) ::
        result | {:error, Cordial.Error.t()} when result: term()
@spec with_connection(
        Cordial.Device.t() | String.t(),
        keyword(),
        (Cordial.Lockdown.Conn.t() -> result)
      ) :: result | {:error, Cordial.Error.t()} when result: term()

@spec start_session(Cordial.Lockdown.Conn.t(), keyword()) ::
        {:ok, Cordial.Session.t()} | {:error, Cordial.Error.t()}

# Either phase
@spec query_type(target(), keyword()) :: {:ok, String.t()} | {:error, Cordial.Error.t()}
@spec get_value(target(), keyword()) :: {:ok, term()} | {:error, Cordial.Error.t()}
# get_value opts: [domain: String.t() | nil, key: String.t() | nil]
@spec pair(target(), keyword()) :: {:ok, map()} | {:error, Cordial.Error.t()}
@spec validate_pair(target(), keyword()) :: :ok | {:error, Cordial.Error.t()}
@spec unpair(target(), keyword()) :: :ok | {:error, Cordial.Error.t()}

# A session only. A Conn returns a :not_authenticated error.
@spec start_service(target(), String.t(), keyword()) ::
        {:ok, %{port: 1..65_535, ssl?: boolean()}} | {:error, Cordial.Error.t()}
@spec stop_session(target(), keyword()) :: :ok | {:error, Cordial.Error.t()}

@spec close(target(), timeout()) :: :ok
```

`Cordial.Lockdown.Conn` and `Cordial.Session` are opaque. Each exports:

```elixir
@spec device(t()) :: Cordial.Device.t()
@spec controlling_process(t(), pid()) :: :ok | {:error, Cordial.Error.t()}
```

### Setup

`connect/2` resolves a UDID through `usbmuxd`, opens the tunnel to port
`62078` and returns, all in the calling process and under one deadline.
It reads no pair record. It accepts `:endpoint`, `:transport`, `:timeout`
and `:max_frame_size`. Replies are read by exact length, so the client
never consumes bytes that belong to a TLS handshake.

`start_session/2` uses `:pair_record` when given and otherwise reads the
record from `usbmuxd` by the device's UDID over the connection's route.
Conflicting endpoint or transport options raise `ArgumentError`. A device
with no usable UDID returns an `:invalid_udid` error before any lookup.

`pair/2` needs a record: pass `:pair_record`, or call it on a session
that authenticated with a record map to use that one. `validate_pair/2` and
`unpair/2` look the record up when none is at hand. A session that
authenticated with a `Cordial.Transport.PairRecord` struct holds decoded
keys, not the wire fields, so it counts as having none. Private keys are
never sent.

### Verification scope

Lynx laws cover the pure machine: privileged requests never reach the wire
before authentication, nothing is sent in cleartext once the device asks
for TLS, a failed upgrade or a timeout closes, a rejected `StartSession`
leaves the machine usable, and `StopSession` sends the exact session ID and
always closes. The driver in `Cordial.Lockdown` is Layer 3. ExUnit covers
it against a scripted transport and real sockets, including deadlines, TLS,
socket ownership and partial usbmuxd replies.

---

## 6. Transport-Agnostic Tunnel (`Cordial.Channel`)

Wraps `{transport, sock}` so callers and service clients never branch on `:gen_tcp` vs `:ssl`:

```elixir
defmodule Cordial.Channel do
  @type t :: %__MODULE__{
          transport: module(),
          socket: term(),
          ssl?: boolean()
        }

  defstruct [:transport, :socket, ssl?: false]
end

# Raw byte / socket operations
@spec send(Cordial.Channel.t(), iodata(), timeout()) :: :ok | {:error, Cordial.Error.t()}
@spec recv(Cordial.Channel.t(), non_neg_integer(), timeout()) ::
        {:ok, binary()} | {:error, Cordial.Error.t()}
@spec setopts(Cordial.Channel.t(), keyword()) :: :ok | {:error, Cordial.Error.t()}
@spec controlling_process(Cordial.Channel.t(), pid()) :: :ok | {:error, Cordial.Error.t()}
@spec handle_msg(Cordial.Channel.t(), term()) ::
        {:data, binary()} | :closed | {:error, Cordial.Error.t()} | :ignore
@spec close(Cordial.Channel.t(), timeout()) :: :ok

# 4-byte big-endian length-prefixed plist helpers (shared by most lockdownd services;
# backed by Pealist `~> 0.3.5` for Apple XML/binary plist encoding & decoding)
@spec send_plist(Cordial.Channel.t(), term()) :: :ok | {:error, Cordial.Error.t()}
@spec recv_plist(Cordial.Channel.t(), timeout()) :: {:ok, term()} | {:error, Cordial.Error.t()}
@spec request_plist(Cordial.Channel.t(), term(), timeout()) ::
        {:ok, term()} | {:error, Cordial.Error.t()}
```

---

## 7. Initial Built-In Services

### `Cordial.Diagnostics` (`com.apple.mobile.diagnostics_relay`)

All functions accept `target` (`%Cordial.Device{}`, `udid`, or a `Cordial.Session`):

```elixir
@spec restart(Cordial.target(), keyword()) :: :ok | {:error, Cordial.Error.t()}
@spec shutdown(Cordial.target(), keyword()) :: :ok | {:error, Cordial.Error.t()}
@spec sleep(Cordial.target(), keyword()) :: :ok | {:error, Cordial.Error.t()}
@spec ioregistry(Cordial.target(), keyword()) :: {:ok, map()} | {:error, Cordial.Error.t()}
# ioregistry opts: [plane: String.t(), name: String.t(), class: String.t()]
@spec mobilegestalt(Cordial.target(), [String.t()], keyword()) ::
        {:ok, map()} | {:error, Cordial.Error.t()}
```

### `Cordial.Syslog` (`com.apple.syslog_relay`)

Supports both blocking pull consumption and non-blocking message delivery with `:gen_tcp`-style `:active` credit backpressure.

#### Blocking Pull (`Enumerable`)

```elixir
@spec with_stream(Cordial.target(), (Cordial.Syslog.Stream.t() -> result)) ::
        result | {:error, Cordial.Error.t()}
      when result: term()
@spec with_stream(Cordial.target(), keyword(), (Cordial.Syslog.Stream.t() -> result)) ::
        result | {:error, Cordial.Error.t()}
      when result: term()
@spec stream(Cordial.target(), keyword()) ::
        {:ok, Cordial.Syslog.Stream.t()} | {:error, Cordial.Error.t()}
@spec close(Cordial.Syslog.Stream.t()) :: :ok
```

Options for `with_stream/3` and `stream/2`: `:endpoint`, `:pair_record`, `:timeout` (default `5_000`), `:recv_timeout` (default `:infinity`), `:max_frame_size` (default `1_048_576`), and `:transport`.

- `with_stream/2,3` calls `stream/2` eagerly (skipping the callback and returning `{:error, %Cordial.Error{}}` unchanged on setup failure), invokes `fun.(stream)` in the calling process, and always calls `close/1` in an `after` block. It returns the callback result unchanged and lets raises, throws, exits, and enumeration errors propagate after cleanup. Consume the stream inside `fun`; returning or enumerating it after `with_stream/2,3` returns hits the closed worker and yields no entries.
- `stream/2` opens `com.apple.syslog_relay` eagerly and starts the same `Cordial.Server.Syslog` worker as `open/3` in passive (`active: false`) mode (so connection and `StartService` errors surface up front), then returns a `%Cordial.Syslog.Stream{}` implementing `Enumerable`.
- Enumeration grants the worker `active` credit in small batches and receives one entry per step; the worker is stopped when the stream reaches EOF, halts early, or errors. `recv_timeout:` bounds the credit grant and wait for each entry together.
- Entries are delivered to the process that called `stream/2`, so only that process can enumerate the stream (any other raises `ArgumentError`).
- Call `Cordial.Syslog.close/1` (e.g. in an `after` block) to stop the worker if a stream may be discarded without ever starting enumeration (including `Enum.take(stream, 0)` and `Stream.take(stream, 0)`, neither of which invokes `Enumerable.reduce/3` on the stream). `close/1` is idempotent.

#### Non-Blocking Push with `:active` Flow Control

```elixir
@type active_mode :: true | false | :once | non_neg_integer()

# Starts a `:temporary` unlinked child under `:cordial`'s internal `Cordial.Syslog.Supervisor`.
# Options:
#   - `into:` (default `self()`) — recipient pid for syslog messages
#   - `active:` (default `:once`) — `true | false | :once | non_neg_integer()`
#   - `max_frame_size:` (default `1_048_576`) — max NUL-delimited entry size in bytes
#   - `name:`, `endpoint:`, `pair_record:`, `timeout:`, `transport:`
@spec open(Cordial.target(), term(), keyword()) :: {:ok, pid()} | {:error, Cordial.Error.t()}

# Update flow-control mode (`active: true | false | :once | non_neg_integer()`):
# Positive integers add to remaining integer credit (or set credit from `false`,
# `true`, or `:once`, matching `:inet.setopts/2`); `0` transitions to passive and
# emits `{tag, :passive}`; negative integers raise `ArgumentError`.
@spec setopts(GenServer.server(), keyword(), timeout()) :: :ok | {:error, Cordial.Error.t()}
@spec stop(GenServer.server(), timeout()) :: :ok
```

Messages delivered to `into`:
```elixir
{tag, {:syslog, entry}}               # null-delimited syslog line (binary)
{tag, :passive}                       # emitted when integer `active: n` credit reaches 0
{tag, :closed}                        # device/usbmuxd closed the syslog stream
{tag, {:error, %Cordial.Error{}}}     # transport or framing error (deferred until buffered valid prefix drains)
```

Lifecycle & backpressure guarantees:
- **Unlinked from consumer:** A device disconnect or crash never exits the consumer; the consumer can `Process.monitor(pid)` if it wants `:DOWN` notifications.
- **Consumer-monitored:** `Cordial.Syslog` monitors `into` and shuts down cleanly (closing the device socket) if `into` exits.
- **TCP-level backpressure:** Backed by pure `Machine.Syslog`, the underlying socket is only armed with `active: :once` when the local parsed-entry queue is empty **and** the consumer has credit (`active == true` or `credit > 0`). Leftover entries from a multi-entry TCP chunk stay buffered in FIFO order while the socket remains passive.

---

## 8. Read-Only AFC Client (`Cordial.AFC`) & Service API Validation

`Cordial.AFC` implements a read-only Apple File Conduit client (`com.apple.afc` by default) to validate Cordial's service extension points against a binary-framed, multi-operation protocol.

### Public API

```elixir
# Local wrapper over any passive %Cordial.Channel{} (no I/O).
# Supports protocol-upgraded services such as com.apple.mobile.house_arrest
# (after Channel.request_plist/3 VendContainer/VendDocuments) and custom/RSD channels.
@spec from_channel(Cordial.Channel.t(), keyword()) :: Cordial.AFC.t()

# Service-opening constructors built on Cordial.open_service/3 and Cordial.with_service/4.
# Default service: "com.apple.afc" (overridable via service:, e.g. "com.apple.crashreportcopymobile").
# with_client/2,3 does not accept %Cordial.Channel{}.
@spec open(Cordial.target(), keyword()) :: {:ok, Cordial.AFC.t()} | {:error, Cordial.Error.t()}
@spec with_client(Cordial.target(), (Cordial.AFC.t() -> result)) :: result | {:error, Cordial.Error.t()}
      when result: term()
@spec with_client(Cordial.target(), keyword(), (Cordial.AFC.t() -> result)) ::
        result | {:error, Cordial.Error.t()} when result: term()

@spec close(Cordial.AFC.t(), timeout()) :: :ok
@spec controlling_process(Cordial.AFC.t(), pid()) :: :ok | {:error, Cordial.Error.t()}

# Read-only operations
@spec list_dir(Cordial.AFC.t(), String.t(), keyword()) ::
        {:ok, [String.t()]} | {:error, Cordial.Error.t()}
@spec stat(Cordial.AFC.t(), String.t(), keyword()) ::
        {:ok, Cordial.AFC.FileInfo.t()} | {:error, Cordial.Error.t()}
@spec with_file(Cordial.AFC.t(), String.t(), (Cordial.AFC.File.t() -> result)) ::
        result | {:error, Cordial.Error.t()} when result: term()
@spec with_file(Cordial.AFC.t(), String.t(), keyword(), (Cordial.AFC.File.t() -> result)) ::
        result | {:error, Cordial.Error.t()} when result: term()
@spec read_chunk(Cordial.AFC.File.t(), pos_integer(), keyword()) ::
        {:ok, binary()} | :eof | {:error, Cordial.Error.t()}
@spec read_file(Cordial.AFC.t(), String.t(), keyword()) ::
        {:ok, binary()} | {:error, Cordial.Error.t()}
```

`Cordial.AFC` and `Cordial.AFC.File` are opaque caller-owned values with no worker process behind them. `Cordial.AFC` wraps `%Cordial.Channel{}`, a Layer 3 2-slot `:atomics` ref (`packet_num`, `closed_flag`), and `:max_frame_size`; `Cordial.AFC.File` holds a 1-slot `:atomics` closed flag so escaped handles return `{:error, %Cordial.Error{reason: :closed}}` without touching the socket.

### Service API Validation Findings (#155)

Prototyping `Cordial.AFC` against `Cordial.open_service/3`, `Cordial.with_service/4`, `Cordial.Channel`, `Cordial.Deadline`, `Cordial.Wire`, and `Cordial.Error` confirmed the following:

1. **Channel ownership & multi-service composition:** A caller-owned passive `%Cordial.Channel{}` with zero background worker processes fits serialized, request/response binary services directly and matches `Cordial.Lockdown.Conn` / `Cordial.Session` ergonomics. Splitting `from_channel/2` from `open/2` and `with_client/3` prevents implicit closure of caller-borrowed channels and lets protocol-upgraded services (`com.apple.mobile.house_arrest` plist handshake → AFC) compose cleanly on the same channel without changing `Cordial.open_service/3` or `Cordial.with_service/4`.
2. **Deadlines:** `Cordial.Deadline` handles setup-only budgets (`with_client/3`, `with_file/4`), single-exchange timeouts (`list_dir/3`, `stat/3`, `read_chunk/3`), and overall multi-step budgets (`read_file/3` across open + chunked reads, paired with a dedicated 2-second timeout for remote handle close in `after` so an expired read deadline still releases the remote handle without leaking it or silently closing an open channel). Pre-send expiry leaves the channel open; post-send expiry closes it to prevent late replies from desynchronizing subsequent exchanges.
3. **Framing:** Exact-length passive `Channel.recv/3` (fixed 40-byte header → validate magic, lengths, `max_frame_size`, and strict `OP_DATA` before reading body → exact `entire_length - 40` body) avoids maintaining an unread client-side byte buffer, while a pre-send `Channel.recv(ch, 0, 0)` idle probe catches unsolicited waiting bytes and closes on desync. Sharing `AFCFrame.decode_header/2` and `decode_body/2` between `Wire.Buffer` (`:afc`) and Layer 3 exact-length reads keeps framing rules single-sourced and Lynx-verifiable.
4. **Structured errors:** `%Cordial.Error{}` required only two additive reason atoms (`:afc_error` for recoverable `OP_STATUS != 0` replies, `:max_bytes_exceeded` for bounded reads) with no translation layer. Recoverable protocol errors stay cleanly separated from stream-desyncing `:invalid_frame` / `:timeout` / `:closed` / `:transport_error` failures.
5. **Required shared changes vs deferred helpers:** Only additive changes were required in shared modules (`:afc_error` and `:max_bytes_exceeded` in `Cordial.Error`, `:afc` in `Cordial.Wire.Buffer`, and internal `Cordial.Options` schemas). `Cordial.open_service/3`, `Cordial.with_service/4`, `Cordial.Channel`, `Cordial.Deadline`, and `@layer_ranks` required no changes. Two internal helper candidates were noted and intentionally deferred until a third synchronous client justifies extraction: a shared passive-channel synchronous exchange helper (idle probe + deadline + exact-length recv + close-on-desync, currently duplicated between `Cordial.Lockdown` and `Cordial.AFC`) and a shared bounded-cleanup timeout helper.

---

## 9. iOS 17.4+ Remote Service Discovery (`Cordial.RSD`)

`Cordial.RSD` opens an encrypted `com.apple.internal.devicecompute.CoreDeviceProxy` userspace IPv6 tunnel through `Cordial.open_service/3` (requiring no host TUN interface or root privileges), discovers the device's advertised services via synchronous RemoteXPC over HTTP/2, caches and refreshes the directory, and opens supported advertised services as passive, caller-owned `%Cordial.Channel{}` values without exposing `SmolNet` stack references or supervisor internals.

### Public API

```elixir
@opaque Cordial.RSD.t()

# Lifecycle
@spec open(Cordial.target(), keyword()) :: {:ok, Cordial.RSD.t()} | {:error, Cordial.Error.t()}
@spec with_tunnel(Cordial.target(), (Cordial.RSD.t() -> result)) ::
        result | {:error, Cordial.Error.t()} when result: term()
@spec with_tunnel(Cordial.target(), keyword(), (Cordial.RSD.t() -> result)) ::
        result | {:error, Cordial.Error.t()} when result: term()
@spec close(Cordial.RSD.t(), timeout()) :: :ok
@spec controlling_process(Cordial.RSD.t(), pid()) :: :ok | {:error, Cordial.Error.t()}

# Discovery & cached directory
@spec services(Cordial.RSD.t()) ::
        {:ok, %{String.t() => Cordial.RSD.Service.t()}} | {:error, Cordial.Error.t()}
@spec info(Cordial.RSD.t()) :: {:ok, map()} | {:error, Cordial.Error.t()}
@spec refresh(Cordial.RSD.t(), keyword()) ::
        {:ok, %{String.t() => Cordial.RSD.Service.t()}} | {:error, Cordial.Error.t()}

# Advertised service channels
@spec open_service(Cordial.RSD.t(), String.t(), keyword()) ::
        {:ok, Cordial.Channel.t()} | {:error, Cordial.Error.t()}
@spec with_service(Cordial.RSD.t(), String.t(), (Cordial.Channel.t() -> result)) ::
        result | {:error, Cordial.Error.t()} when result: term()
@spec with_service(Cordial.RSD.t(), String.t(), keyword(), (Cordial.Channel.t() -> result)) ::
        result | {:error, Cordial.Error.t()} when result: term()
```

### Ownership, Caching & Refresh Semantics

- **Setup & borrowed sessions:** `open/2` and `with_tunnel/3` accept `%Cordial.Device{}`, UDID, or a borrowed `Cordial.Session` (left open after `open/2` returns and reusable across repeated opens; an unauthenticated `Cordial.Lockdown.Conn` returns `:not_authenticated`). Setup runs in the calling process under one absolute `:timeout` deadline (default `10_000` ms) and hands the proxy channel to an unlinked `:temporary` worker under `:cordial`'s internal `Cordial.RSD.Supervisor`.
- **Optional `:smolnet` dependency:** Requires `{:smolnet, "~> 0.8"}`. When absent, `open/2` and `with_tunnel/3` still validate targets, options, endpoints, and routes before returning `{:error, %Cordial.Error{reason: :tunnel_error, detail: :smolnet_unavailable}}`.
- **Directory caching & FIFO refresh:** `services/1` and `info/1` read the last good cached snapshot immediately without blocking on an in-flight `refresh/2`. `refresh/2` reuses the handle's stable 16-byte peer UUID, serializes concurrent refreshes in FIFO order with independent per-caller `:timeout` deadlines, and preserves the last good directory on failure or timeout.
- **Channel vs tunnel lifetimes:** `open_service/2,3` and `with_service/3,4` look up the service in the tunnel's current directory (so entries removed by `refresh/2` return `:service_not_found` and moved ports connect to the updated port) and return a passive, caller-owned `%Cordial.Channel{}`. Closing a service channel closes only that TCP stream and leaves the tunnel open. Closing the tunnel (`close/1,2`, `with_tunnel/2,3` exit, owner death, device unplug, or stopping `:cordial`) stops the `SmolNet` stack and closes all live service channels opened over it.

### Supported vs Rejected Protocol & Encryption Modes

Because `CoreDeviceProxy` itself runs over an authenticated, TLS-encrypted `lockdownd` channel, `open_service/2,3` inspects each `%Cordial.RSD.Service{}` descriptor before connecting and enforces explicit boundaries rather than silently returning an unusable plaintext channel:

- **Supported — raw TCP services:** services with `uses_remote_xpc?: false` (`"UsesRemoteXPC"` absent or `false`), no extra socket-layer encryption/TLS flags, and no unsupported transport, protocol, or pairing properties connect directly over the tunnel and return `%Cordial.Channel{ssl?: false}`.
- **Supported — lockdown shim services (`*.shim.remote`):** services matching the same property requirements whose advertised name ends in `".shim.remote"` (such as `"com.apple.afc.shim.remote"`) additionally complete the two-reply length-prefixed plist `RSDCheckin` (`ProtocolVersion: "2"`) / `StartService` negotiation within `:timeout` (closing the channel on error, timeout, or handshake-time `"EnableServiceSSL" => true`) before returning the passive `%Cordial.Channel{}` ready for the service's native protocol.
- **Rejected (`{:error, %Cordial.Error{reason: :unsupported_service, detail: ...}}`):**
  - RemoteXPC services (`"UsesRemoteXPC" => true` or non-boolean `"UsesRemoteXPC"`).
  - Extra socket-layer encryption/TLS requirements (`"EncryptSocketData"`, `"EnableServiceSSL"`, `"RequiresEncryption"`, `"RequiresSSL"`, `"RequiresTLS"`, `"UsesEncryption"`, `"UseTLS"`, `"UseSSL"`, `"EnableSSL"` set to `true` or non-boolean, in `"Properties"`, top-level `raw`, or an `RSDCheckin` reply).
  - Non-TCP/non-raw transports or protocols (`"Transport"`, `"TransportType"`, `"SocketType"`, `"Protocol"`, `"ProtocolType"` outside plain TCP/stream/raw/lockdown) or unsupported pairing negotiation (`"RequiresPairing"`, `"RequiresRemotePairing"`).

### High-Level Client Composition & `Cordial.target()` Decision

High-level clients compose with `Cordial.RSD` through channel constructors such as `Cordial.AFC.from_channel/2`:

```elixir
Cordial.RSD.with_tunnel(device, fn rsd ->
  Cordial.RSD.with_service(rsd, "com.apple.afc.shim.remote", fn channel ->
    afc = Cordial.AFC.from_channel(channel)
    Cordial.AFC.list_dir(afc, "/")
  end)
end)
```

`Cordial.target()` is intentionally **not** broadened to include `Cordial.RSD.t()`: `Cordial.target()` models `usbmuxd`/`lockdownd` targets that negotiate classic service names (`"com.apple.afc"`) via `lockdownd` `StartService` and per-service TLS, whereas RSD services use distinct catalogue names (`"com.apple.afc.shim.remote"`), tunnel-level encryption, and explicit channel scoping. `Cordial.AFC.from_channel/2` establishes a zero-ambiguity contract without implicit channel closure or speculative target overloading.

---

## 10. Future Extension Path

- **Additional `lockdownd` services:** AFC writes/deletion, `Cordial.HouseArrest` (composing `Channel.request_plist/3` with `Cordial.AFC.from_channel/2`), `Cordial.Apps` (`installation_proxy`), `Cordial.Screenshot`, etc. all follow the same pattern — accept `Cordial.target()`, open a `Cordial.Channel` via `Cordial.open_service/3`, and keep wire framing/state machines pure in Layer 1 for Lynx verification.
- **RemoteXPC service clients over `Cordial.RSD`:** General client support for advertised RSD services with `"UsesRemoteXPC" => true` (such as `com.apple.coredevice.appservice` and `com.apple.coredevice.diagnosticsservice`), building on the existing Lynx-verified `Wire.HTTP2`, `Wire.XPC`, and `Machine.RemoteXPC` layers.
- **Broader hardware coverage:** The read-only physical-device smoke test passed over USB on iOS 27.2 and over Wi-Fi on iOS 27.2.1 (2027-01-02; see `README.md`). Earlier iOS versions and plain TCP services that are not `*.shim.remote` shims remain untested on hardware. Record further results separately from mock + two-`SmolNet`-stack ExUnit coverage.
