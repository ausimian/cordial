# Cordial

An Elixir/OTP library for communicating with iOS devices over `usbmuxd` and `lockdownd`.

With Cordial you can discover attached devices, watch hotplug attach/detach events, query device properties and run diagnostics, read files over AFC, stream device syslog, open raw TCP or TLS-upgraded `lockdownd` service tunnels, and open iOS 17.4+ Remote Service Discovery (`CoreDeviceProxy`) tunnels and advertised services.

## Prerequisites

- **Local `usbmuxd` daemon** — built into macOS; on Linux, install and run the `usbmuxd` daemon. Remote `usbmuxd` endpoints over TCP are also supported via `endpoint: {:tcp, host, port}`.
- **Attached iOS device** — connected over USB or Wi-Fi/network.
- **Existing trust/pairing relationship** — the device must already trust this host ("Trust This Computer") with a stored pair record in `usbmuxd`.
  - **No pairing required:** discovery (`Cordial.devices/1`, `Cordial.device/2`, `Cordial.read_buid/1`, `Cordial.Monitor`), raw TCP tunnels (`Cordial.connect/3`), and unauthenticated `lockdownd` connections (`Cordial.Lockdown.connect/2`, `Cordial.Lockdown.with_connection/3`).
  - **Pairing required (pair record needed):** `Cordial.with_session/3`, `Cordial.Lockdown.start_session/2`, `Cordial.open_service/3`, `Cordial.with_service/4`, `Cordial.AFC`, `Cordial.Syslog`, `Cordial.Diagnostics`, and `Cordial.RSD`. These look up the pair record from `usbmuxd` automatically unless `:pair_record` is supplied.

## Installation

Requires Elixir `~> 1.18`. Cordial is pre-release and not yet published to Hex, so depend on the Git repository:

```elixir
def deps do
  [
    {:cordial, git: "https://github.com/ausimian/cordial.git"}
  ]
end
```

### Optional `smolnet` dependency (iOS 17.4+ RSD tunnels)

[`smolnet`](https://hex.pm/packages/smolnet) (`{:smolnet, "~> 0.8.0", optional: true}`) is an **optional** dependency used by `Cordial.Transport.SmolNet` and iOS 17.4+ `CoreDeviceProxy` userspace IPv6 tunnels. Consumers who only use `usbmuxd` and `lockdownd` services (`Cordial.Lockdown`, `Cordial.Monitor`, `Cordial.AFC`, `Cordial.Diagnostics`, `Cordial.Syslog`) do not need to install `smolnet` or its precompiled Rust NIF.

To enable `Cordial.Transport.SmolNet` and RSD tunnels, add `{:smolnet, "~> 0.8"}` to your application's `deps` (SmolNet Hex packages provide precompiled NIFs for GNU/Linux x86-64/AArch64 and Apple Silicon macOS 14+; other targets require building SmolNet from source with Rust 1.91+). Without `smolnet`, Cordial compiles cleanly and SmolNet/tunnel calls return an explicit `%Cordial.Error{}` (`:smolnet_unavailable`).

## Quick Start

All examples below are read-only and avoid reading or printing pairing credentials.

### 1. Discover devices and read `DeviceName`

```elixir
case Cordial.devices() do
  {:ok, []} ->
    {:error, :no_devices}

  {:ok, [device | _rest]} ->
    Cordial.with_session(device, fn session ->
      Cordial.Lockdown.get_value(session, key: "DeviceName")
    end)

  {:error, %Cordial.Error{} = error} ->
    {:error, error}
end
```

If you already know a device's UDID, call `Cordial.device(udid)` (prefers USB when attached over both USB and network) or pass the UDID string directly to `Cordial.with_session/3`.

> **Calling-process rule for connections and sessions:** a `Cordial.Lockdown.Conn` or `Cordial.Session` is an opaque value wrapping a passive socket with no worker process behind it. Call functions that take a connection or session from the owning process, one request at a time. To hand one to another process, transfer ownership with `Cordial.Lockdown.Conn.controlling_process/2` or `Cordial.Session.controlling_process/2`.

`Cordial.with_session/3` connects, authenticates (upgrading to TLS when `lockdownd` requests it), sends a best-effort `StopSession` on return or exit (within the remaining `:timeout`, capped at 2 seconds), and closes the socket. To hold a session longer, manage it explicitly inside your own process:

```elixir
{:ok, conn} = Cordial.Lockdown.connect(device)
{:ok, session} = Cordial.Lockdown.start_session(conn)
# A successful start_session/2 consumes `conn`; use `session` from here on.
{:ok, name} = Cordial.Lockdown.get_value(session, key: "DeviceName")
:ok = Cordial.Lockdown.stop_session(session)
```

Through the `Inspect` protocol, `inspect(session)` displays only the device label (for example `#Cordial.Session<...>`) and omits pairing credentials (passing `structs: false` bypasses `Inspect`). Note that `Cordial.read_pair_record/2` returns the raw pair record including private keys; avoid logging or printing its return value.

### 2. Watch hotplug events with `Cordial.Monitor`

`Cordial.Monitor` is opt-in (`:cordial` starts no monitor by default, performing no background I/O unless configured). You can either enable a reconnecting monitor via application config or add `Cordial.Monitor` to your own supervision tree:

```elixir
# Option A: Opt-in application-managed reconnecting monitor (config/config.exs):
#   config :cordial, :monitor, true
# Then call Cordial.Monitor.devices/0, subscribe/1, unsubscribe/1 directly.

# Option B: Caller-supervised monitor in your own supervision tree:
children = [
  # One-shot (default, reconnect: false):
  {Cordial.Monitor, name: MyApp.DeviceMonitor},
  # Or with opt-in reconnection and device reconciliation:
  {Cordial.Monitor, name: MyApp.ReconnectingMonitor, reconnect: true}
]
```

Then subscribe atomically to receive the current snapshot and subsequent events:

```elixir
tag = make_ref()
{:ok, _devices} = Cordial.Monitor.subscribe(MyApp.DeviceMonitor, tag)

receive do
  {^tag, {:attached, device}} -> {:attached, device.udid}
  {^tag, {:detached, device}} -> {:detached, device.udid}
  {^tag, {:disconnected, %Cordial.Error{} = error}} -> {:disconnected, error}
  {^tag, :reconnected} -> :reconnected
  {^tag, :closed} -> :closed
  {^tag, {:error, %Cordial.Error{} = error}} -> {:error, error}
after
  5_000 -> :no_events
end

:ok = Cordial.Monitor.unsubscribe(MyApp.DeviceMonitor, tag)
```

- **One-shot mode (`reconnect: false`, default):** `child_spec/1` uses `restart: :transient` with `stop_on_close?: true` and `trap_exit?: true`. Terminal `usbmuxd` closures stop cleanly with `{:shutdown, %Cordial.Error{}}` without burning restart intensity, and the monitor stays stopped until restarted explicitly with `Supervisor.restart_child/2` using the child ID (`:name`, defaulting to `Cordial.Monitor`). While stopped, calls such as `subscribe/2` return `{:error, %Cordial.Error{reason: :closed}}`. Orderly supervisor shutdown notifies active subscribers with `{tag, :closed}`. Direct `Cordial.Monitor.start_link/1` calls default `stop_on_close?: false` and `trap_exit?: false` and support only one-shot mode.
- **Reconnecting mode (`reconnect: true | keyword()`):** `child_spec/1` delegates to `Cordial.Monitor.Supervisor` (`:rest_for_one` over an internal worker `DynamicSupervisor` hosting `Cordial.Server.Monitor` with `restart: :temporary`, followed by an internal coordinator with `restart: :transient` registered under `:name`, defaulting to `Cordial.Monitor`). On retryable outages (`:closed`, `:transport_error`, `:timeout`), subscribers receive `{tag, {:disconnected, %Cordial.Error{}}}` once, stale devices are cleared (no synthetic `:detached` events; `devices/1,2` returns `{:error, %Cordial.Error{reason: :disconnected, detail: last_error}}`), and the monitor reconnects using capped exponential backoff with downward jitter (`:initial_delay`, `:max_delay`, `:jitter`, `:max_attempts`, `:retry_initial?`). Before the first failed connect attempt (under `retry_initial?: true` or immediately after a coordinator restart), `devices/1,2` returns `%Cordial.Error{reason: :disconnected, detail: nil}` and new subscribers receive `{tag, {:disconnected, %Cordial.Error{reason: :disconnected}}}`. On recovery, subscribers receive `{tag, :reconnected}` followed immediately by `{tag, {:attached, device}}` for coalesced devices (sorted by `id`) and all subsequent hotplug events. Non-retryable errors (`:usbmux_error`, `:invalid_frame`) and exhausted `:max_attempts` (`:reconnect_exhausted`) log an error, deliver a single terminal event, and demonitor subscribers; deliberate `stop/1,2` and supervisor shutdown deliver `{tag, :closed}` cleanly without logging an error. Recover after a terminal stop by calling `Supervisor.terminate_child/2` followed by `Supervisor.restart_child/2` on the parent supervisor with the child ID (`:name`, defaulting to `Cordial.Monitor`).
- **Startup handshake:** With `retry_initial?: false` (the default for direct `child_spec/1` and `start_link/1`), startup waits for `usbmuxd`'s initial `Listen` `Result` acknowledgement within `:timeout` (default `5_000` ms) before returning `{:ok, pid}`. With `retry_initial?: true` (the default under `config :cordial, :monitor`), startup returns immediately without blocking on initial I/O and retries in the background.

### 3. Read syslog with bounded cleanup

`Cordial.Syslog.with_stream/3` opens `com.apple.syslog_relay` eagerly so setup errors surface immediately, passes a lazy `%Cordial.Syslog.Stream{}` (`Enumerable`) to your callback, and always calls `Cordial.Syslog.close/1` in an `after` block — even if the callback ignores the stream, calls `Enum.take(stream, 0)`, or raises:

```elixir
Cordial.Syslog.with_stream(device, [recv_timeout: 5_000], fn stream ->
  Enum.take(stream, 10)
end)
```

Consume the stream inside the callback; returning it or enumerating it after `with_stream/3` returns hits the closed worker and yields no entries. Only the calling process may enumerate the stream (any other raises `ArgumentError`). Unlike request/response calls, stream enumeration **raises** `%Cordial.Error{}` on timeout (including `recv_timeout` expiry while quiet), transport, or framing errors.

To hold a stream beyond a callback, call `Cordial.Syslog.stream/2` directly and wrap consumption in `try ... after Cordial.Syslog.close(stream)`.

For non-blocking push delivery with `:gen_tcp`-style `:active` credit backpressure, use `Cordial.Syslog.open/3` (with `active: :once | true | false | non_neg_integer()` and optional `into: consumer_pid`), replenish credit via `Cordial.Syslog.setopts/3`, and stop via `Cordial.Syslog.stop/2`. Consumers receive `{tag, {:syslog, entry}}`, `{tag, :passive}`, `{tag, :closed}`, or `{tag, {:error, %Cordial.Error{}}}`.

### 4. Raw TCP forwarding vs named `lockdownd` services

Use `Cordial.connect/3` for a raw TCP port tunnel through `usbmuxd` `Connect` (no `lockdownd` session, no `StartService`, and no TLS upgrade). Use `Cordial.open_service/3` or `Cordial.with_service/4` for named `lockdownd` services (`StartService` -> `usbmuxd` `Connect` -> optional TLS upgrade):

```elixir
# Raw TCP port tunnel (e.g. a device-side listener speaking a custom protocol)
with {:ok, channel} <- Cordial.connect(device, 8100) do
  try do
    # Speak the target port's protocol using Channel.send/3 and Channel.recv/3
    Cordial.Channel.recv(channel, 0, 1_000)
  after
    Cordial.Channel.close(channel)
  end
end

# Named lockdownd service scoped to a callback
Cordial.with_service(device, "com.apple.mobile.diagnostics_relay", [timeout: 5_000], fn channel ->
  result = Cordial.Channel.request_plist(channel, %{"Request" => "IORegistry"}, 5_000)
  _ = Cordial.Channel.request_plist(channel, %{"Request" => "Goodbye"}, 1_000)
  result
end)
```

For `com.apple.mobile.diagnostics_relay`, `Cordial.Diagnostics` wraps this pattern with `ioregistry/2`, `mobilegestalt/3`, `sleep/2`, `restart/2`, and `shutdown/2`. When keeping a channel beyond a callback, call `Cordial.open_service/3` and close it with `Cordial.Channel.close/2`.

### 5. Browse and read files with `Cordial.AFC`

`Cordial.AFC` provides a read-only Apple File Conduit (`com.apple.afc`) client over a caller-owned `Cordial.Channel` with no background worker process:

```elixir
Cordial.AFC.with_client(device, fn afc ->
  with {:ok, entries} <- Cordial.AFC.list_dir(afc, "/"),
       {:ok, info} <- Cordial.AFC.stat(afc, "/DCIM"),
       {:ok, bytes} <- Cordial.AFC.read_file(afc, "/hello.txt", max_bytes: 65_536) do
    {:ok, %{entries: entries, dcim: info.type, bytes: bytes}}
  end
end)
```

- Use `Cordial.AFC.with_file/4` and `Cordial.AFC.read_chunk/3` to stream chunks with guaranteed best-effort remote handle cleanup (`OP_FILE_CLOSE` with a dedicated 2-second timeout) on normal return, early halt, or exception; if `OP_FILE_CLOSE` itself times out or fails in flight, the underlying AFC client is closed to prevent desync.
- Pass `service: "com.apple.crashreportcopymobile"` (or another AFC-speaking service) to `open/2` or `with_client/3`, or wrap an already-upgraded channel (such as `com.apple.mobile.house_arrest` after a `VendContainer` plist exchange, or an RSD service channel from `Cordial.RSD.open_service/3`) with `Cordial.AFC.from_channel/2`.

### 6. iOS 17.4+ Remote Service Discovery (`Cordial.RSD`)

Requires the optional `{:smolnet, "~> 0.8"}` dependency (see [Optional `smolnet` dependency](#optional-smolnet-dependency-ios-174-rsd-tunnels)).

`Cordial.RSD.with_tunnel/2,3` opens a `CoreDeviceProxy` userspace IPv6 tunnel (no host TUN interface or root privileges required), runs the initial RemoteXPC service discovery handshake under a single `:timeout` deadline, yields an opaque node-local `Cordial.RSD` handle, and tears down the tunnel and network stack automatically on return, `raise`, `throw`, or `exit`. Compose channel-based clients like `Cordial.AFC.from_channel/2` directly over `Cordial.RSD.with_service/3,4`:

```elixir
Cordial.RSD.with_tunnel(device, fn rsd ->
  {:ok, services} = Cordial.RSD.services(rsd)
  # Re-fetch after device state changes (e.g. DDI mount) over the same tunnel:
  # {:ok, services} = Cordial.RSD.refresh(rsd)

  if Map.has_key?(services, "com.apple.afc.shim.remote") do
    Cordial.RSD.with_service(rsd, "com.apple.afc.shim.remote", fn channel ->
      afc = Cordial.AFC.from_channel(channel)

      with {:ok, entries} <- Cordial.AFC.list_dir(afc, "/"),
           {:ok, info} <- Cordial.AFC.stat(afc, "/DCIM"),
           {:ok, bytes} <- Cordial.AFC.read_file(afc, "/hello.txt", max_bytes: 65_536) do
        {:ok, %{entries: entries, dcim: info.type, bytes: bytes}}
      end
    end)
  else
    {:error, :afc_shim_not_advertised}
  end
end)
```

To hold a tunnel or service channel beyond a callback, use `Cordial.RSD.open/1,2` (closed with `Cordial.RSD.close/1,2`; transferable with `Cordial.RSD.controlling_process/2`) and `Cordial.RSD.open_service/2,3` (returns a passive, caller-owned `%Cordial.Channel{}`; closed with `Cordial.Channel.close/2`; transferable with `Cordial.Channel.controlling_process/2`).

- **Supported vs rejected service modes:**
  - **Supported:** plain TCP services (`uses_remote_xpc?: false`, no extra socket-layer encryption/TLS or unsupported transport/protocol properties) and `*.shim.remote` lockdown shim services (which additionally complete the two-reply `RSDCheckin` / `StartService` plist negotiation automatically within `:timeout`). The `CoreDeviceProxy` channel itself is already encrypted over `lockdownd` TLS.
  - **Rejected explicitly (`{:error, %Cordial.Error{reason: :unsupported_service}}`):** RemoteXPC services (`"UsesRemoteXPC" => true`), services requiring extra socket-layer encryption/TLS (`"EncryptSocketData"`, `"EnableServiceSSL"`, `"RequiresEncryption"`, `"RequiresSSL"`, `"RequiresTLS"`, `"UsesEncryption"`, `"UseTLS"`, `"UseSSL"`, `"EnableSSL"`), and services advertising non-TCP transports/protocols or unsupported pairing requirements.
- **Limitations:** Services with `"UsesRemoteXPC" => true` (such as `com.apple.coredevice.appservice`) are discovered in `services/1` and `info/1` but do not yet have a general RemoteXPC service client and are rejected by `open_service/2,3`. `Cordial.target()` intentionally stays scoped to `usbmuxd`/`lockdownd` targets; compose RSD channels via channel constructors such as `Cordial.AFC.from_channel/2`.

#### Physical-Device Smoke Test (iOS 17.4+ RSD)

> **Hardware validation status:** Verified on 2027-01-02 against two physical iPhones: one running **iOS 27.2** over USB and one running **iOS 27.2.1** over Wi-Fi. Both runs covered tunnel setup, service discovery, refresh, read-only AFC over `com.apple.afc.shim.remote`, explicit rejection of a `UsesRemoteXPC` service, tunnel teardown, a tunnel opened from a borrowed `Cordial.Session`, and repeated 8.3 MB uploads at the default MTU. Both devices answered the default MTU request with 16,000. Earlier iOS versions and plain TCP services that are not `*.shim.remote` shims have not been tested on hardware.
>
> This was a manual run. Automated RSD verification uses mock `usbmuxd`, real TLS, and two real `SmolNet` userspace IPv6 stacks in ExUnit, alongside Lean 4 Lynx proofs for wire framing and state machines. Record further hardware results here, separately from mock coverage.

To run a read-only physical-device smoke test against an attached, trusted, unlocked iOS 17.4+ device (with `{:smolnet, "~> 0.8"}` installed):

```sh
mix run -e '
  {:ok, [device | _]} = Cordial.devices()
  IO.inspect(device.connection_type, label: "connection_type")

  result =
    Cordial.RSD.with_tunnel(device, [timeout: 15_000], fn rsd ->
      {:ok, services} = Cordial.RSD.services(rsd)
      IO.inspect(map_size(services), label: "discovered_services")

      {:ok, refreshed} = Cordial.RSD.refresh(rsd, timeout: 15_000)
      IO.inspect(map_size(refreshed), label: "refreshed_services")

      Cordial.RSD.with_service(rsd, "com.apple.afc.shim.remote", [timeout: 10_000], fn ch ->
        afc = Cordial.AFC.from_channel(ch)

        with {:ok, entries} <- Cordial.AFC.list_dir(afc, "/"),
             {:ok, dcim} <- Cordial.AFC.stat(afc, "/DCIM") do
          {:ok, %{entries: entries, dcim: dcim}}
        end
      end)
    end)

  IO.inspect(result, label: "smoke_test_result")
'
```

## Ownership & Lifecycle

Cordial separates **caller-owned values** (no process behind them) from **process workers**:

| Resource / entry point | Kind | Owner / Supervision | Lifetime & cleanup |
| --- | --- | --- | --- |
| `Cordial.Lockdown.Conn` | Value (passive socket) | Calling process (no worker) | Socket closes when owner exits or on `Cordial.Lockdown.close/2`. A successful `Cordial.Lockdown.start_session/2` consumes the `Conn`; stop using it. A rejected `StartSession` leaves it usable. |
| `Cordial.Session` | Value (passive socket) | Calling process (no worker) | Socket closes when owner exits, on `Cordial.Lockdown.stop_session/2`, or on `Cordial.Lockdown.close/2`. Holds the pair record for service TLS and omits it on `inspect/1`. |
| `Cordial.Channel` | Value (passive socket) | Calling process (no worker) | Socket closes when owner exits or on `Cordial.Channel.close/2`. Transfer ownership with `Cordial.Channel.controlling_process/2`. |
| `Cordial.AFC`, `Cordial.AFC.File` | Value (passive channel / scoped remote handle) | Calling process (no worker) | Channel closes on `Cordial.AFC.close/2` or when `Cordial.AFC.with_client/3` exits. `Cordial.AFC.with_file/4` and `Cordial.AFC.read_file/3` mark the handle closed locally and send best-effort `OP_FILE_CLOSE` with a dedicated 2-second timeout in `after` (closing the underlying AFC client if `OP_FILE_CLOSE` fails in flight). Transfer ownership with `Cordial.AFC.controlling_process/2`. |
| `Cordial.with_session/3`, `Cordial.Lockdown.with_connection/3`, `Cordial.with_service/4`, `Cordial.AFC.with_client/3` | Scoped helpers | Calling process | Closes resources acquired for the callback on return, raise, throw, or exit. `with_service/4` and `AFC.with_client/3` leave a borrowed `Cordial.Session` open. A session started inside `with_connection/3` takes over the socket and belongs to the callback. |
| `Cordial.Syslog.with_stream/3`, `Cordial.Syslog.stream/2`, `Cordial.Syslog.open/3` | Process worker | Library-supervised (`restart: :temporary`, unlinked) under `:cordial`'s internal supervision tree (the internal supervisor name is not part of the public API) | Monitors consumer (`:into` for `open/3`, defaulting to `self()`; caller for `stream/2` and `with_stream/3`) and opener during setup. Exits with `{:noproc, _}` (closing the channel) if `:cordial` is not started. Stopping `:cordial` closes sockets, sends `{tag, :closed}` to push consumers, and ends pull streams cleanly. `with_stream/3` always calls `Cordial.Syslog.close/1` in an `after` block; when using `stream/2` directly, pair it with `close/1` if enumeration may be skipped. |
| `Cordial.RSD` (`open/1,2`, `with_tunnel/2,3`, `open_service/2,3`, `with_service/3,4`) | Opaque handle + supervised tunnel worker (service channels are caller-owned passive `Cordial.Channel` values) | Library-supervised (`restart: :temporary`, unlinked) under `:cordial`'s internal supervision tree | Monitors tunnel owner (`self()` on `open/2`, transferable via `Cordial.RSD.controlling_process/2`). Exits with `{:noproc, _}` (closing setup resources) if `:cordial` is not started. `with_tunnel/2,3` closes the tunnel on return or exit; `open_service/2,3` / `with_service/3,4` open passive caller-owned channels whose closure leaves the tunnel open. Closing the tunnel, owner exit, device unplug, or stopping `:cordial` stops the userspace network stack and closes all live service channels opened over it. |
| `Cordial.Monitor` | Process worker (or supervisor when `:reconnect` enabled) | Caller-supervised (`child_spec/1`, `start_link/1`, or `Cordial.Monitor.Supervisor`) or opt-in under `Cordial.Supervisor` via `config :cordial, :monitor` | One-shot (`reconnect: false`, default): `child_spec/1` defaults `stop_on_close?: true`, `trap_exit?: true`, `restart: :transient`; direct `start_link/1` defaults `stop_on_close?: false`, `trap_exit?: false`. Reconnecting (`reconnect: true \| keyword()`): supervised via `Cordial.Monitor.Supervisor` (`Server.Monitor` + coordinator), clears stale attachments on `{tag, {:disconnected, err}}`, reconciles on `{tag, :reconnected}`, and honors `stop_on_close?` on terminal failures. Monitors subscribers and removes them on exit. |

- **Borrowed sessions:** Passing a `Cordial.Session` to `Cordial.open_service/3`, `Cordial.with_service/4`, `Cordial.AFC.open/2`, `Cordial.AFC.with_client/3`, `Cordial.Diagnostics`, `Cordial.Syslog`, or `Cordial.RSD.open/2` / `with_tunnel/3` issues one `StartService` request on it and leaves it open. Call from the process owning the session, one request at a time. The session supplies the route, so `:host_id`, `:system_buid`, and conflicting `:endpoint` or `:transport` options raise `ArgumentError`, while `:timeout`, `:pair_record`, and each function's own options (`:service`/`:max_frame_size` for `Cordial.AFC`; `:plane`/`:name`/`:class` for `Cordial.Diagnostics.ioregistry/2`; `:recv_timeout`/`:max_frame_size` for `Cordial.Syslog.stream/2` and `with_stream/3`; `:into`/`:active`/`:name`/`:max_frame_size` for `Cordial.Syslog.open/3`; `:mtu`/`:uuid`/`:handshake` for `Cordial.RSD.open/2` and `with_tunnel/3`) still apply. For `Cordial.Syslog` and `Cordial.RSD`, the worker owns only the opened service/proxy channel, so the session can be closed as soon as the stream, worker, or RSD handle is returned (or inside a `with_stream/3` / `with_tunnel/3` callback).
- **Stopping `:cordial`:** `Cordial.Syslog` workers, `Cordial.RSD` tunnel workers, and any opt-in `config :cordial, :monitor` supervisor live under `:cordial`'s application tree and stop cleanly (closing sockets/stacks and delivering `{tag, :closed}` to active subscribers) when `:cordial` stops. Caller-owned values (`Conn`, `Session`, `Channel` over `usbmuxd`) and caller-supervised `Cordial.Monitor` processes are unaffected when `:cordial` stops.
- **Node-local ownership:** Device attachments, connections, sessions, channels, and service workers belong to the BEAM node that created them. Do not serialize or share them across nodes; pass a UDID for fresh discovery on another node.
- **Hot code upgrades:** `Cordial.Lockdown.Conn` and `Cordial.Session` are opaque values that are not guaranteed to survive a hot upgrade; close and reconnect after upgrading.

## Error Handling

Fallible request/response operations return `{:ok, value} | {:error, %Cordial.Error{}}` (or `:ok | {:error, %Cordial.Error{}}`). `%Cordial.Error{}` carries structured `:reason` and `:detail` fields, with human-readable formatting performed lazily by `Exception.message/1`:

```elixir
case Cordial.with_session(udid, &Cordial.Lockdown.get_value(&1, key: "DeviceName")) do
  {:ok, name} ->
    {:ok, name}

  {:error, %Cordial.Error{reason: :device_not_found}} ->
    {:error, :not_attached}

  {:error, %Cordial.Error{reason: :pair_record_not_found}} ->
    {:error, :not_paired}

  {:error, %Cordial.Error{reason: :lockdown_error, detail: "PasswordProtected"}} ->
    {:error, :unlock_device}

  {:error, %Cordial.Error{reason: reason}} when reason in [:timeout, :closed] ->
    {:error, reason}

  {:error, %Cordial.Error{} = error} ->
    {:error, Exception.message(error)}
end
```

Common `:reason` atoms include `:device_not_found`, `:pair_record_not_found`, `:service_not_found`, `:unsupported_service`, `:usbmux_error`, `:lockdown_error`, `:diagnostics_error`, `:afc_error`, `:tunnel_error`, `:xpc_error`, `:rsd_error`, `:max_bytes_exceeded`, `:tls_failed`, `:not_authenticated`, `:invalid_state`, `:invalid_udid`, `:invalid_pair_record`, `:invalid_frame`, `:transport_error`, `:closed`, `:timeout`, `:disconnected`, and `:reconnect_exhausted`.

- **Exceptions and exits:** Enumerating a `Cordial.Syslog.Stream` raises `%Cordial.Error{}` on timeout, transport, or framing errors. Calling `Cordial.Syslog.open/3`, `stream/2`, or `with_stream/3` when `:cordial` is not started exits with `{:noproc, _}` (after closing the opened channel). A failed `Cordial.Monitor.start_link/1` exits a non-trapping linked caller with `%Cordial.Error{}`.
- **Disconnects and timeouts on `Lockdown` values:** A device error reply leaves the connection or session usable (except `StopSession`, which always closes the socket). A timeout once writing starts, a transport error, a malformed frame, or unsolicited bytes waiting on the socket closes it; later requests return `{:error, %Cordial.Error{reason: :closed}}`. A timeout that expires before anything is written returns `:timeout` and leaves the value usable.
- **Programming errors:** Invalid positional arguments, malformed keyword lists, unknown option keys, invalid option values, and conflicting route overrides raise `ArgumentError` or `FunctionClauseError` before I/O, omitting option values from messages.

## Architecture & Formal Verification

Cordial uses [Pealist](https://github.com/ausimian/pealist) for Apple Property List encoding/decoding and a strictly acyclic layered architecture (enforced by `boundary` and `laws/layer_dependencies_laws_test.exs`):

- **Layer 0** — `Cordial.Error`, `Cordial.Device` (leaf types)
- **Layer 1** — `Cordial.Wire` (`MuxFrame`, `LengthFrame`, `NullFrame`, `AFCFrame`, `CDTunnel`, `IPv6Frame`, `HTTP2`, `XPC`, `Buffer`) and `Cordial.Machine` (`AFC`, `Backoff`, `DeviceRegistry`, `Lockdown`, `RemoteXPC`, `Syslog`) — pure framing and Sans-I/O state machines
- **Layer 2** — `Cordial.Server` (`Monitor`, `Syslog`) — `GenServer` orchestration over injected `Cordial.Transport` and `Cordial.Codec` behaviours
- **Layer 3** — `Cordial.Transport.Socket`, `Cordial.Transport.SmolNet`, `Cordial.Transport.PairRecord`, `Cordial.Lockdown`, `Cordial.Lockdown.Conn`, `Cordial.Session`, `Cordial.Channel`, `Cordial.Monitor`, `Cordial.Monitor.Supervisor`, `Cordial.AFC`, `Cordial.AFC.File`, `Cordial.AFC.FileInfo`, `Cordial.Diagnostics`, `Cordial.RSD`, `Cordial.RSD.Service`, `Cordial.Syslog`, and `Cordial`

Lean 4 laws via [Lynx](https://github.com/josevalim/lynx) live under `laws/`:

- **Wire & buffer laws** (`laws/wire_laws_test.exs`, `laws/cd_tunnel_ipv6_laws_test.exs`, `laws/http2_xpc_laws_test.exs`) — `swap16` bounds/involution, raw and plist roundtrips for `LengthFrame` and `MuxFrame`, `NullFrame` roundtrip, `AFCFrame` roundtrip and header validation, `Buffer.feed/2` totality and TCP fragmentation invariance across `:mux`, `:length`, `:null`, and `:afc`; `CDTunnel` framing, MTU/port/netmask bounds, `IPv6Frame` framing/totality/fragmentation invariance, and `CDTunnel` → `IPv6Frame` handoff transition; `HTTP2` frame codecs and incremental `feed/3` totality/fragmentation invariance; and `XPC` wrapper and binary object v5 roundtrips, bounds, and depth limits.
- **State machine laws** (`laws/machine_laws_test.exs`, `laws/remote_xpc_laws_test.exs`) — `DeviceRegistry` attach/detach, `Backoff` bounded exponential jitter, `max_attempts` exhaustion/reset, and retryability classification, `Lockdown` auth gating, port range validation, TLS upgrade cleartext blocking, TLS failure close, rejected `StartSession` recovery, `StopSession` session ID and close semantics, in-flight timeout close, `Syslog` passive/`once`/integer-credit transitions, FIFO ordering, and deferred framing error draining, `AFC` `packet_num` mismatch close, recoverable `OP_STATUS` error recovery, in-flight timeout close, and closed-state rejection, and `RemoteXPC` handshake transitions, stream 1 / stream 3 buffer isolation, terminal `GOAWAY`/`RST_STREAM`/error/closed absorption, timeout semantics, and `PING` ACK preservation.
- **Server laws** (`laws/monitor_laws_test.exs`, `laws/syslog_server_laws_test.exs`, `laws/syslog_server_unbounded_laws_test.exs`, `laws/harness_laws_test.exs`) — `Server.Monitor` startup handshake, delayed/rejected `Listen`, post-unsubscribe suppression, cleanup, and unbounded consistency/deadlock freedom; `Server.Syslog` credit conservation, passive mode, opener/consumer lifecycle, deferred framing error draining, and unbounded invariants; and `FakeTransport`/`FakeDevicePeer` harness reachability and cleanup laws.

Layer 3 I/O and integration behaviour — including `Cordial.RSD` tunnels, RemoteXPC discovery/refresh, `RSDCheckin` shim negotiation, protocol/encryption enforcement, and `Cordial.AFC.from_channel/2` end-to-end flows — is verified by ExUnit tests against mock `usbmuxd`, real TLS, and two real `SmolNet` userspace IPv6 stacks (plus `CORDIAL_WITHOUT_SMOLNET=1` compile/test verification).

See [API_DESIGN.md](./API_DESIGN.md) for the complete API design specification and [LYNX_PROOF_PLAN.md](./LYNX_PROOF_PLAN.md) for the verification plan.

## Roadmap

The following items are **planned and not yet shipped**:

- Full read/write AFC operations (writes, directory creation, rename, deletion — read-only `Cordial.AFC` is available now)
- Additional `lockdownd` services (`HouseArrest`, `Apps` / `installation_proxy`, `Screenshot`)
- General RemoteXPC service clients for `UsesRemoteXPC: true` RSD services (tunneling, discovery, raw TCP services, and `*.shim.remote` lockdown shims are available now via `Cordial.RSD`)

## Development

```sh
# Install dependencies and run compilation, format --check-formatted, Credo, and ExUnit
mix deps.get
mix precommit

# Type checking and ExDoc generation
mix dialyzer
mix docs --warnings-as-errors

# Kernel-checked Lean 4 laws via Lynx (requires Lean 4 via elan)
MIX_ENV=laws mix deps.get
mix test.laws

# Check layer boundaries only
mix test.laws laws/layer_dependencies_laws_test.exs

# Refresh Lake builds for VS Code Lean 4 LSP / Infoview in laws/postlude/*
mix laws.ide
```
