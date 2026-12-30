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

### Resource ownership

Cordial is node-local. Use device attachments, Lockdown sessions, channels
and service workers on the BEAM node that created them. Serialisation and
cross-node reuse are unsupported. Cordial cannot detect every transferred
resource. An attachment ID is meaningful only to the daemon that issued it.

Use a UDID for fresh discovery, for example
`Cordial.device(udid, endpoint: {:tcp, host, port})`. The daemon can run on
a remote host. Keep discovery, authentication, service negotiation and
tunnel use on one BEAM node.

A borrowed session can be a local PID or a registered name. Each operation
resolves a name once and rejects remote PIDs. For example,
`Cordial.with_session(name, fn pid -> Cordial.Lockdown.query_type(pid) end)`
passes the resolved PID to the callback and leaves the worker running.

A name change cannot redirect an in-flight operation. A later call by name
can select a new worker. Pass the callback PID to both Lockdown and service
calls to keep using the same worker. Coordinate session changes with its
owner until the callback returns.

```elixir
Cordial.with_session(name, fn pid ->
  with {:ok, _type} <- Cordial.Lockdown.query_type(pid) do
    Cordial.Diagnostics.restart(pid)
  end
end)
```

### Decision for authenticated targets (#150)

Keep the current PID callbacks for compatibility. For the next breaking
API, choose an opaque `Cordial.Session.t()` for borrowed high-level targets.
The proposal in this section leaves today's public signatures unchanged.

Resolving once per operation costs no extra worker state and already
protects against name rebinding. But the PID identifies a connection.
A phase check only tells us that a session was active at that instant.
After a plaintext stop, the same PID can authenticate again. A raw
`StartService` queued behind both requests runs in the new session.
The Lockdown machine test exercises this ordering. TLS stop already closes
the connection. Closing plaintext connections too would break callers
that reuse them and would still leave connected and authenticated workers
indistinguishable in the type. A handle preserves reuse at the cost of
tracking one authentication through the queue.

#### Proposed API and migration

```elixir
@type device_target :: Cordial.Device.t() | String.t()
@type target :: device_target() | Cordial.Session.t()
```

First add `Lockdown.session/1` and `/2` with an optional `:timeout`.
Resolve a local PID or name once and ask that worker for its active
generation in one call. Return `:not_authenticated` for `:connected`,
`:closed` for a closed worker and `:invalid_state` with the observed phase
for setup, authentication, TLS upgrade or stop in progress.

Accept handles in high-level calls and in Lockdown's `get_value`,
`query_type`, `phase`, `start_service` and `stop_session`. All five check
the generation when given a handle. The first three still work before
authentication with a raw worker reference. A caller migrating from a
registered name could borrow a session as follows.

```elixir
alias Cordial.{Diagnostics, Lockdown}

with {:ok, session} <- Lockdown.session(name) do
  Cordial.with_session(session, fn borrowed ->
    with {:ok, _type} <- Lockdown.query_type(borrowed) do
      Diagnostics.restart(borrowed)
    end
  end)
end
```

For an owned device or UDID scope, introduce `as: :session` before
deprecating raw targets. Keep the option valid after the breaking release
so callers can migrate once.

```elixir
Cordial.with_session(udid, [as: :session], fn session ->
  Cordial.Diagnostics.restart(session)
end)
```

Owned scopes should obtain the handle directly from the successful
authentication reply. Expose the same choice to manual owners through
`Lockdown.start_session(pid, return: :session)`, returning `{:ok, session}`.
Keep both this option and the default `:ok` success result across the
breaking release. A separate `Lockdown.session(pid)` would borrow whichever
authentication is current at lookup time.

The proposed `with_session` option accepts only `as: :session`. Other
values, including `:pid`, raise `ArgumentError` before I/O. Introduce it
for all targets together, then warn before changing the default.

| Target | During migration, without `as:` | With `as: :session` |
| --- | --- | --- |
| Device or UDID | Pass the owned worker PID | Pass the new handle |
| Handle | Validate and pass the same handle | Same, so generic wrappers can use the option |
| Raw PID or name | Resolve once and pass the authenticated worker PID | Borrow as in `Lockdown.session/2` and pass the handle |

In the deprecation release, emit a warning for every device or UDID
`with_session` call that omits `as: :session`. Also warn on raw server
targets in the facade, Diagnostics and Syslog regardless of options.
In the breaking release, remove raw server targets from `target()` and
pass handles to all `with_session` callbacks. Keep `as: :session` as a
no-op for all remaining targets. One-shot calls such as
`Cordial.Diagnostics.restart(udid)` stay unchanged.

Use `Cordial.Session.monitor/1` to monitor worker death from a handle.
Connection-only operations such as pairing, starting authentication and
stopping the worker reject handles with `ArgumentError`. Use the PID from
`Lockdown.open/2` or `Lockdown.with_connection` for those operations.
Low-level Lockdown calls keep accepting OTP references.

#### Proposed lifetime and dispatch rules for handles

- In Layer 2, `Cordial.Server.LockdownConn` supplies a fresh reference
  with each `StartSession` request. The pure Layer 1 machine promotes it
  to the active generation only after authentication and any required TLS
  upgrade succeed. It never generates references or sends them on the wire.
  Layer 3 wraps just the local PID and active reference in the opaque handle.
  This adds no worker and exposes no route, session ID or pairing material.
  Opacity helps prevent accidental misuse and provides no access control.
- Borrowing validates the handle before entering the callback. It neither
  reserves the session nor transfers ownership. Returning or raising leaves
  a borrowed session alone. An owned device or UDID scope still tears down
  its worker on exit. A saved handle cannot extend that lifetime.
- Carry the expected generation with each request and compare at dispatch,
  including when draining the queue. Disconnect or worker death returns
  `:closed`. While stopping, new borrows return `:invalid_state` with detail
  `:stopping`. Protocol requests queued behind the stop wait for its
  outcome, subject to their own deadlines. A completed stop clears the
  generation even on a device error. TLS stop closes the connection.
  After plaintext stop the old handle returns `:stale_session` both
  before and after reauthentication.
  An unsent stop that expires leaves the active generation intact.
  Never retry by name or UDID.
- If stop wins the queue, a stale open sends no `StartService` and opens
  no tunnel. If service negotiation wins, capture its route and any needed
  TLS credentials for that generation before dispatching the next request.
  The caller may finish connecting after stop. Never read a later session's
  credentials. Apply this rule to raw targets during migration too.
  Today's separate credential lookup after `StartService` can race with
  reauthentication. An opened channel has its own lifetime.
- Reject remote worker references with `:invalid_target` before negotiation,
  regardless of endpoint (#77). Keep TCP access to remote daemons through
  a local worker. Use its original device, endpoint and transport (#142),
  rejecting conflicting overrides before `StartService`. No host alias
  checks are needed.

Before enabling handles, extend the Lockdown authentication and session ID
laws to check that stale requests emit no wire action and that the active
generation changes only on successful authentication or invalidation.
Model fresh references as distinct inputs in the `LockdownConn` laws and
check that failed attempts never publish them. Repeat the name-rebinding
and borrowed-lifetime tests with handles, including a dead original PID.
Exercise both queue orders above, reuse the same wire ID after a plaintext
stop, and verify that only the fresh handle succeeds. Check route conflicts
and colliding device IDs against two local mock daemons.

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
- `:invalid_target` — a Lockdown server or supervisor reference resolves to a remote process
- `:closed` — peer or local socket closed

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
end
```

A discovered device represents one attachment. Discovery and Monitor snapshots
and events retain its endpoint and transport. Passing the
device to a connection or service reuses that endpoint and transport without
another lookup. Conflicting overrides raise before connecting.

Hand-built devices with no origin still use explicit options or local defaults.
After a detach or daemon restart, look up the UDID again on the intended
endpoint because the numeric device ID may now refer to another phone.

### Shared Option Conventions

Each operation accepts only its documented options. For duplicate keys the
first value wins. Today, when borrowing a session, `Cordial.with_session/3`
accepts only a timeout and matching endpoint or transport. The proposal
in section 1 adds `as: :session` for both borrowed and owned scopes.
Checking the route needs a worker lookup. Opening a service can also
supply a pair record for channel TLS. Syslog worker options apply
independently of the session.

Common options where supported:

- `endpoint:` — `usbmuxd` endpoint, defaults to `{:local, "/var/run/usbmuxd"}` or accepts `{:tcp, host, port}`
- `pair_record:` — explicit pair record map/struct override (defaults to reading via `usbmuxd`)
- `supervisor:` — local `DynamicSupervisor` name or PID for `open/*` functions (defaults to `Cordial.WorkerSupervisor`)
- `timeout:` — operation timeout in milliseconds or `:infinity`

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

# Pass the authenticated worker PID to the callback. Leave borrowed sessions open.
# For owned sessions, attempt StopSession and tear down the connection on exit.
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

# Scope a service channel to a callback. The timeout covers setup only.
# Close the channel on return, raise, throw or exit. Leave borrowed sessions open.
@spec with_service(target(), String.t(), (Cordial.Channel.t() -> result)) ::
        result | {:error, Cordial.Error.t()} when result: term()
@spec with_service(target(), String.t(), keyword(), (Cordial.Channel.t() -> result)) ::
        result | {:error, Cordial.Error.t()} when result: term()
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

`Cordial.Lockdown` is a stateful client for `lockdownd`. It handles setup and delegates to `Cordial.Server.LockdownConn` in the same process for request serialization, `StartSession`, mid-stream TLS upgrade, `StartService`, pairing, and `StopSession`.

Use `with_connection` for inspection and pairing. It opens a fresh worker
owned by the caller and runs the callback before authentication. It accepts
the options of `open/2` except `:owner`. Cleanup waits up to two seconds
for the worker to stop and close the socket, then continues in the background
if necessary. If the callback starts a session, the scope still closes the
connection without sending `StopSession`. Call `stop_session/2` explicitly
or use `Cordial.with_session/3` to manage authentication and shutdown together.

```elixir
@spec with_connection(Cordial.Device.t() | String.t(), (pid() -> result)) ::
        result | {:error, Cordial.Error.t()} when result: term()
@spec with_connection(Cordial.Device.t() | String.t(), keyword(), (pid() -> result)) ::
        result | {:error, Cordial.Error.t()} when result: term()

# Long-lived unlinked temporary child under Cordial.WorkerSupervisor
# (or custom `supervisor:`). Caller may `Process.monitor(pid)`.
@spec open(Cordial.Device.t() | String.t(), keyword()) ::
        {:ok, pid()} | {:error, Cordial.Error.t()}

# For callers placing a connection directly under their own supervisor:
@spec start_link(keyword()) :: GenServer.on_start()
@spec await_ready(GenServer.server()) :: :ok | {:error, Cordial.Error.t()}
@spec phase(GenServer.server(), keyword()) ::
        {:ok, :connecting | Cordial.Machine.Lockdown.phase()} | {:error, Cordial.Error.t()}

@spec query_type(GenServer.server()) :: {:ok, String.t()} | {:error, Cordial.Error.t()}
@spec get_value(GenServer.server(), keyword()) :: {:ok, term()} | {:error, Cordial.Error.t()}
# get_value opts: [domain: String.t() | nil, key: String.t() | nil]

@spec start_session(GenServer.server(), keyword()) :: :ok | {:error, Cordial.Error.t()}
@spec stop_session(GenServer.server()) :: :ok | {:error, Cordial.Error.t()}
@spec start_service(GenServer.server(), String.t()) ::
        {:ok, %{port: 1..65_535, ssl?: boolean()}} | {:error, Cordial.Error.t()}

@spec pair(GenServer.server(), keyword()) :: {:ok, map()} | {:error, Cordial.Error.t()}
@spec validate_pair(GenServer.server(), keyword()) :: :ok | {:error, Cordial.Error.t()}
@spec unpair(GenServer.server(), keyword()) :: :ok | {:error, Cordial.Error.t()}

@spec stop(GenServer.server()) :: :ok | {:error, Cordial.Error.t()}
```

### Migrating linked connections

`start_link/1` starts connecting automatically and returns before setup
finishes. Wait for readiness before making a protocol call.

```elixir
with {:ok, pid} <- Cordial.Lockdown.start_link(device: udid, timeout: 5_000),
     :ok <- Cordial.Lockdown.await_ready(pid) do
  Cordial.Lockdown.query_type(pid)
end
```

The default child spec is temporary. If you configure restarts, every
replacement starts connecting automatically with a fresh setup timeout.

```elixir
child = Supervisor.child_spec({Cordial.Lockdown, device: udid, name: MyLockdown},
  restart: :transient
)
{:ok, _sup} = Supervisor.start_link([child], strategy: :one_for_one)
Cordial.Lockdown.await_ready(MyLockdown)
```

A setup failure stops the worker normally, so the transient child above
restarts only on abnormal exits. A permanent child will restart
after a normal stop and repeated failures may exhaust the supervisor's
restart intensity. A client that reaches a stopped worker gets `:closed`.
Use `open/2` to wait for setup and receive the original error synchronously.

### Setup and ownership

The worker owns the socket from creation. For Unix sockets and IP addresses,
both entry points initiate the connection inside `init/1` using OTP's
internal `:prim_inet.async_connect` function. This uses the inet driver directly,
so the VM's default TCP backend and connect options do not apply to these
sockets. Hostnames use `:gen_tcp.connect/4` after startup to preserve address
family selection and retries. Custom transports also connect after startup. Calls handled while a socket connect
is pending report `:connecting` via `phase/2` or fail with `:invalid_state`
for protocol operations.

The worker exchanges ListDevices and Connect requests synchronously after
startup. These exchanges leave the supervisor free to start other workers.
The worker cannot process calls, including `stop/2`, while it waits for a
reply. Prefer a finite timeout. With `timeout: :infinity`, a silent daemon
can block this worker indefinitely.

One deadline covers worker startup, discovery, tunnel setup and activation.
A busy supervisor can delay the start call itself. The opener must survive
until `open/2` succeeds. An optional `:owner` controls the entire lifetime.
An independent watcher stops the connection if either process exits during
its period of responsibility, even when a socket operation blocks.
If graceful shutdown stalls, the watcher kills the worker. This can take
an unprotected linked caller down with it.

### Verification scope

The Lynx server laws exercise the protocol callbacks in
`Cordial.Server.LockdownConn` with modeled attachment, transports and timers.
The unbounded invariant assumes the law client has no opener or owner.
The runtime worker delegates to those callbacks after activation in the
same process. ExUnit covers that transition, real sockets, deadlines, TLS,
process monitors and partial usbmuxd replies. The laws do not model those races.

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
