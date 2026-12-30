# Cordial — Top-Level API Design

This document defines the public Elixir/OTP API for **Cordial** (v1 scope and extension path) and how it maps onto the Lynx-verified layered architecture in [LYNX_PROOF_PLAN.md](./LYNX_PROOF_PLAN.md).

---

## 1. Design Principles

1. **Strictly Acyclic Layers (Lynx-Friendly)**
   Dependencies flow strictly downward:
   `Types/Error (Layer 0)` → `Wire (Layer 1)` → `Machine (Layer 1)` → `Server (Layer 2)` → `Public API & Transport (Layer 3)`.
   All polymorphic target resolution, default socket wiring, and supervision live in Layer 3 so Layers 1 and 2 remain clean for Lean 4 verification via Lynx.

2. **No Unsolicited Background I/O on Boot**
   - `Cordial.Monitor` (which holds a persistent socket to `usbmuxd`) is **opt-in**: callers add it to their own supervision tree when they want hotplug events.
   - `Cordial.Application` starts only an **empty `DynamicSupervisor`** (`Cordial.WorkerSupervisor`) doing no I/O on startup. Dynamically opened workers (`Cordial.Syslog.open/3`, `Cordial.Lockdown.open/2`, and future `Cordial.RSD.open/2`) run under it with `restart: :temporary`, so they are never linked to the consumer process. Callers can override this with `supervisor: MyApp.Sup` when they want ownership of shutdown ordering.

3. **One Structured Error Type End-to-End**
   Every fallible function returns `{:ok, value}` or `{:error, %Cordial.Error{}}` (or `:ok | {:error, %Cordial.Error{}}`). `%Cordial.Error{}` is constructed directly in Layers 1 and 2 with structured fields only (`:reason`, `:detail`), and human-readable formatting happens lazily in `Exception.message/1` — no translation layer and no protocol dispatch in verified paths.

4. **Polymorphic Targets at the Top Level**
   High-level helpers accept any of:
   - `%Cordial.Device{}` — avoids an extra `ListDevices` round-trip
   - `udid :: String.t()` — resolved via `usbmuxd`
   - `conn :: GenServer.server()` — an already-open `Cordial.Lockdown` session

   When given a `%Cordial.Device{}` or `udid`, one-shot helpers open and cleanly tear down an ephemeral session automatically.

5. **Extensible to All iOS Services & iOS 17.4+ RSD Tunnels**
   v1 covers the core `usbmuxd` + `lockdownd` foundation, raw TCP tunneling, generic service opening, `Cordial.Diagnostics`, and `Cordial.Syslog`. The abstractions (`Channel`, `target`, `WorkerSupervisor`) are shaped so additional services (`AFC`, `Apps`, `Screenshot`, etc.) and iOS 17.4+ RSD tunnels via `CoreDeviceProxy` drop in cleanly without breaking changes.

---

## Distributed Erlang and Resource Ownership

Cordial is node-local. Device attachments, Lockdown sessions, channels and
service workers belong to the BEAM instance that created them. Keep discovery,
authentication, service negotiation, tunnel use and cleanup together. Return
data to the caller once the operation finishes.

```elixir
:erpc.call(device_node, Cordial, :with_session, [
  udid,
  fn conn -> Cordial.Lockdown.get_value(conn, key: "DeviceName") end
])
```

For fresh discovery on a different node, send the UDID and select the daemon
on that node, for example `Cordial.device(udid, endpoint: {:tcp, host, port})`.
A remote TCP daemon is supported. Transferring a discovered device or borrowing
a session from another VM now returns `{:error, %Cordial.Error{reason: :invalid_target}}`
even for a routable TCP address. A daemon issues attachment IDs locally, so
matching endpoint strings cannot establish ownership. No DNS or loopback
classification is needed. Custom supervisors must run locally. A remote
supervisor is rejected at worker startup, which can follow service negotiation.

A borrowed session can still be a PID or a registered name. Each operation
resolves a name once and uses the local PID throughout. A callback passed to
`with_session` now receives that PID even for a named session. For example,
`Cordial.with_session(name, fn pid -> Cordial.Lockdown.query_type(pid) end)`
leaves the borrowed worker running. Pass the same PID to `Cordial.open_service/3`
and close the returned channel on the owning node. Never serialise raw PIDs
for transfer between unnamed VMs. A decoded PID can identify an unrelated
local process because those VMs share the name `:nonode@nohost`.

This prevents a name change from redirecting an in-flight operation. It does
not pin the authentication lifetime across calls. A later call by name can
select a new worker, and the same worker can stop and start a session. A future
opaque session handle (#150) would need to bind both the local PID and the
authentication lifetime, expiring on disconnect or `StopSession`.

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
- `:device_not_found` — `detail` is the requested UDID or device ID
- `:pair_record_not_found` — `detail` is the UDID
- `:supervisor_not_found` — `detail` is the `supervisor:` reference, which names no running `DynamicSupervisor`
- `:tls_failed` — `detail` is the underlying `:ssl` reason
- `:not_authenticated` — attempted a privileged call (e.g. `StartService`) before `StartSession`
- `:invalid_state` — operation not valid in the current machine phase
- `:invalid_frame` — malformed wire header or plist payload
- `:transport_error` — `detail` is the socket error reason
- `:invalid_target` — a discovered attachment, Lockdown session or supervisor belongs to another VM
- `:closed` — peer or local socket closed

`{:error, %Cordial.Error{}}` is for conditions the caller cannot rule out in
advance. Misuse (an argument of the wrong type, options that are not a keyword
list, or an out-of-range option value such as a negative `:timeout`) is a
programming error and raises (`FunctionClauseError` or `ArgumentError`) before
any I/O.

### `Cordial.Device`

```elixir
defmodule Cordial.Device do
  @type connection_type :: :usb | :network | String.t() | nil
  @type origin :: %{endpoint: term(), transport: module(), vm: binary()}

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
end
```

A discovered device represents one attachment. Discovery and Monitor snapshots
and events retain its endpoint, transport and originating node. Passing the
device to a connection or service reuses that endpoint and transport without
another lookup. Conflicting overrides raise before connecting. The VM
marker remains valid when distribution starts. Do not persist attachments.

Hand-built devices with no origin still use explicit options or local defaults.
After a detach or daemon restart, look up the UDID again on the intended
endpoint because the numeric device ID may now refer to another phone.

### Shared Option Conventions

All Layer 3 entrypoints accept an optional keyword list `opts`. Initially we focus on the defaults, keeping these option names reserved for forward compatibility:
- `endpoint:` — `usbmuxd` endpoint, defaults to `{:local, "/var/run/usbmuxd"}` or accepts `{:tcp, host, port}`
- `pair_record:` — explicit pair record map/struct override (defaults to reading via `usbmuxd`)
- `supervisor:` — local `DynamicSupervisor` name or PID for `open/*` functions (defaults to `Cordial.WorkerSupervisor`)
- `timeout:` — operation timeout in milliseconds

---

## 3. Top-Level Facade (`Cordial`)

Stateless one-shot operations and tunnel entrypoints (require no supervised `Monitor` process):

```elixir
@type target :: Cordial.Device.t() | String.t() | GenServer.server()

# Discovery & usbmuxd metadata
@spec devices(keyword()) :: {:ok, [Cordial.Device.t()]} | {:error, Cordial.Error.t()}
@spec device(String.t(), keyword()) :: {:ok, Cordial.Device.t()} | {:error, Cordial.Error.t()}
@spec read_buid(keyword()) :: {:ok, String.t()} | {:error, Cordial.Error.t()}
@spec read_pair_record(String.t(), keyword()) :: {:ok, map()} | {:error, Cordial.Error.t()}

# Scoped authenticated lockdown session: opens, starts TLS session, runs `fun.(conn)`,
# and guarantees StopSession + close on return or exception.
@spec with_session(target(), keyword(), (pid() -> result)) ::
        result | {:error, Cordial.Error.t()}
        when result: term()

# Raw TCP port forwarding over usbmuxd `Connect` (e.g. WebDriverAgent, SSH, custom port)
@spec connect(Cordial.Device.t() | String.t(), :inet.port_number(), keyword()) ::
        {:ok, Cordial.Channel.t()} | {:error, Cordial.Error.t()}

# Open any named lockdownd service: StartService -> usbmuxd Connect -> optional TLS upgrade.
# Works for built-in services, third-party services, and future CoreDeviceProxy (iOS 17.4+).
@spec open_service(target(), String.t(), keyword()) ::
        {:ok, Cordial.Channel.t()} | {:error, Cordial.Error.t()}
```

---

## 4. Hotplug Monitor (`Cordial.Monitor`)

Opt-in `GenServer` wrapping `Cordial.Server.Monitor`, maintaining a long-lived `usbmuxd` `Listen` stream and broadcasting attach/detach events to subscribers.

```elixir
# Add to caller's supervision tree:
children = [
  {Cordial.Monitor, name: MyApp.DeviceMonitor}
]

@spec start_link(keyword()) :: GenServer.on_start()
@spec devices(GenServer.server()) :: {:ok, [Cordial.Device.t()]} | {:error, Cordial.Error.t()}

# Atomically returns the current device list and registers the caller under `tag`.
# Subscriptions are scoped by `{caller_pid, tag}` and idempotent for duplicate `{pid, tag}`.
@spec subscribe(GenServer.server(), term()) ::
        {:ok, [Cordial.Device.t()]} | {:error, Cordial.Error.t()}

@spec unsubscribe(GenServer.server(), term()) :: :ok
```

### Notifications Delivered to Subscriber

The caller supplies `tag` (typically a `reference()`, though any Erlang term is valid):

```elixir
{tag, {:attached, %Cordial.Device{}}}
{tag, {:detached, %Cordial.Device{}}}
{tag, :closed}                        # usbmuxd closed the Listen stream (or monitor stopped)
{tag, {:error, %Cordial.Error{}}}     # transport, framing, or usbmuxd Listen error
```

- `Cordial.Monitor` monitors every subscribed process and automatically removes its subscriptions if it exits.
- Because `Machine.DeviceRegistry` retains the `%Cordial.Device{}` record by `id`, detach notifications deliver the full `%Cordial.Device{}` struct (including `:udid`).
- When the `Listen` stream closes or fails, `Cordial.Monitor` delivers a single terminal notification (`{tag, :closed}` or `{tag, {:error, %Cordial.Error{}}}`) to every current subscriber and demonitors all subscribers. `Cordial.Monitor.child_spec/1` enables `stop_on_close?: true` with `restart: :transient` so supervised workers stop cleanly with `{:shutdown, %Cordial.Error{}}` without exhausting a caller's supervision tree restart budget, while direct `start_link/1` calls default `stop_on_close?: false` so non-trapping linked callers stay alive to handle the terminal notification (callers may pass `stop_on_close?: true` to opt in).

---

## 5. Lockdown Sessions (`Cordial.Lockdown`)

Stateful `lockdownd` client wrapping `Cordial.Server.LockdownConn`, managing request serialization, `StartSession`, mid-stream TLS upgrade, `StartService`, pairing, and `StopSession`.

```elixir
# Preferred for callers: unlinked `:temporary` child under `Cordial.WorkerSupervisor`
# (or custom `supervisor:`). Caller may `Process.monitor(pid)`.
@spec open(Cordial.Device.t() | String.t(), keyword()) ::
        {:ok, pid()} | {:error, Cordial.Error.t()}

# For callers placing a connection directly under their own supervisor:
@spec start_link(keyword()) :: GenServer.on_start()

@spec query_type(GenServer.server()) :: {:ok, String.t()} | {:error, Cordial.Error.t()}
@spec get_value(GenServer.server(), keyword()) :: {:ok, term()} | {:error, Cordial.Error.t()}
# get_value opts: [domain: String.t() | nil, key: String.t() | nil]

@spec start_session(GenServer.server(), keyword()) :: :ok | {:error, Cordial.Error.t()}
@spec stop_session(GenServer.server()) :: :ok | {:error, Cordial.Error.t()}
@spec start_service(GenServer.server(), String.t()) ::
        {:ok, %{port: :inet.port_number(), ssl?: boolean()}} | {:error, Cordial.Error.t()}

@spec pair(GenServer.server(), keyword()) :: {:ok, map()} | {:error, Cordial.Error.t()}
@spec validate_pair(GenServer.server(), keyword()) :: :ok | {:error, Cordial.Error.t()}
@spec unpair(GenServer.server(), keyword()) :: :ok | {:error, Cordial.Error.t()}

@spec stop(GenServer.server()) :: :ok | {:error, Cordial.Error.t()}
```

Pair record lookup in `start_session/2` uses the connection's route.
Conflicting endpoint or transport options raise `ArgumentError`.
`stop/2` returns `:ok` for a stopped local worker and an `:invalid_target`
error for a remote worker.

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
@spec send(Cordial.Channel.t(), iodata()) :: :ok | {:error, Cordial.Error.t()}
@spec recv(Cordial.Channel.t(), non_neg_integer(), timeout()) ::
        {:ok, binary()} | {:error, Cordial.Error.t()}
@spec setopts(Cordial.Channel.t(), keyword()) :: :ok | {:error, Cordial.Error.t()}
@spec controlling_process(Cordial.Channel.t(), pid()) :: :ok | {:error, Cordial.Error.t()}
@spec handle_msg(Cordial.Channel.t(), term()) ::
        {:data, binary()} | :closed | {:error, Cordial.Error.t()} | :ignore
@spec close(Cordial.Channel.t()) :: :ok

# 4-byte big-endian length-prefixed plist helpers (shared by most lockdownd services;
# backed by Pealist `~> 0.3.0` for Apple XML/binary plist encoding & decoding)
@spec send_plist(Cordial.Channel.t(), term()) :: :ok | {:error, Cordial.Error.t()}
@spec recv_plist(Cordial.Channel.t(), timeout()) :: {:ok, term()} | {:error, Cordial.Error.t()}
@spec request_plist(Cordial.Channel.t(), term(), timeout()) ::
        {:ok, term()} | {:error, Cordial.Error.t()}
```

---

## 7. Initial Built-In Services

### `Cordial.Diagnostics` (`com.apple.mobile.diagnostics_relay`)

All functions accept `target` (`%Cordial.Device{}`, `udid`, or active `Cordial.Lockdown` pid):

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
@spec stream(Cordial.target(), keyword()) ::
        {:ok, Cordial.Syslog.Stream.t()} | {:error, Cordial.Error.t()}
@spec close(Cordial.Syslog.Stream.t()) :: :ok
```

- Opens `com.apple.syslog_relay` eagerly and starts the same `Cordial.Server.Syslog` worker as `open/3` in passive (`active: false`) mode (so connection and `StartService` errors surface up front), then returns a `%Cordial.Syslog.Stream{}` implementing `Enumerable`.
- Enumeration grants the worker `active` credit in small batches and receives one entry per step; the worker is stopped when the stream reaches EOF, halts early, or errors. `recv_timeout:` bounds the wait for each entry.
- Entries are delivered to the process that called `stream/2`, so only that process can enumerate the stream (any other raises `ArgumentError`).
- Call `Cordial.Syslog.close/1` (e.g. in an `after` block) to stop the worker if a stream may be discarded without ever starting enumeration (including `Enum.take(stream, 0)` and `Stream.take(stream, 0)`, neither of which invokes `Enumerable.reduce/3` on the stream). `close/1` is idempotent.

#### Non-Blocking Push with `:active` Flow Control

```elixir
@type active_mode :: true | false | :once | non_neg_integer()

# Starts a `:temporary` unlinked child under `Cordial.WorkerSupervisor` (or `supervisor:`).
# Options:
#   - `into:` (default `self()`) — recipient pid for syslog messages
#   - `active:` (default `:once`) — `true | false | :once | non_neg_integer()`
#   - `supervisor:` — optional DynamicSupervisor override
@spec open(Cordial.target(), term(), keyword()) :: {:ok, pid()} | {:error, Cordial.Error.t()}

# Update flow-control mode (`active: true | false | :once | non_neg_integer()`):
# Positive integers add to remaining integer credit (or set credit from `false`,
# `true`, or `:once`, matching `:inet.setopts/2`); `0` transitions to passive and
# emits `{tag, :passive}`; negative integers raise `ArgumentError`.
@spec setopts(GenServer.server(), keyword()) :: :ok | {:error, Cordial.Error.t()}
@spec stop(GenServer.server()) :: :ok
```

Messages delivered to `into`:
```elixir
{tag, {:syslog, entry}}               # null-delimited syslog line (binary)
{tag, :passive}                       # emitted when integer `active: n` credit reaches 0
{tag, :closed}                        # device/usbmuxd closed the syslog stream
{tag, {:error, %Cordial.Error{}}}     # transport or framing error
```

Lifecycle & backpressure guarantees:
- **Unlinked from consumer:** A device disconnect or crash never exits the consumer; the consumer can `Process.monitor(pid)` if it wants `:DOWN` notifications.
- **Consumer-monitored:** `Cordial.Syslog` monitors `into` and shuts down cleanly (closing the device socket) if `into` exits.
- **TCP-level backpressure:** Backed by pure `Machine.Syslog`, the underlying socket is only armed with `active: :once` when the local parsed-entry queue is empty **and** the consumer has credit (`active == true` or `credit > 0`). Leftover entries from a multi-entry TCP chunk stay buffered in FIFO order while the socket remains passive.

---

## 8. Future Extension Path

- **Additional `lockdownd` services:** `Cordial.AFC`, `Cordial.HouseArrest`, `Cordial.Apps` (`installation_proxy`), `Cordial.Screenshot`, etc. all follow the same pattern — accept `Cordial.target()`, open a `Cordial.Channel` via `Cordial.open_service/3`, and keep wire framing/state machines pure in Layer 1 for Lynx verification.
- **iOS 17.4+ RSD Tunnels (`Cordial.RSD`):**
  - Opens `"com.apple.internal.devicecompute.CoreDeviceProxy"` through `Cordial.open_service/3` (reusing verified `Lockdown` + TLS).
  - Runs as an unlinked `:temporary` child under `Cordial.WorkerSupervisor` (`Cordial.RSD.open(target, opts)`), with pure Sans-I/O protocol machines in Layer 1.
  - Exposes `Cordial.RSD.services(rsd)` and `Cordial.RSD.open_service(rsd, service_name)` for iOS 17.4+ developer services.
