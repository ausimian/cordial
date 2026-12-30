Lockdown connections and sessions are now values. `Cordial.Lockdown.connect/2`
returns a connection and `start_session/2` turns it into a `Cordial.Session`.
No Lockdown process runs behind either, so the worker API is gone. See
"Migrating from the worker API" in the API design guide.

### Added

- `Cordial.Lockdown.connect/2` opens an unauthenticated
  `Cordial.Lockdown.Conn` in the calling process. `Cordial.Lockdown.close/1`
  closes a connection or session without sending anything.
- `Cordial.Session` is the authenticated session returned by
  `Cordial.Lockdown.start_session/2`. It keeps the pair record it
  authenticated with for service TLS and never prints it.
- `Cordial.Lockdown.Conn.controlling_process/2` and
  `Cordial.Session.controlling_process/2` hand the socket to another
  process.
- `Cordial.Lockdown.with_connection/2` and `/3` open a fresh connection
  for inspection or pairing and close it when the callback finishes.
  Authentication is opt-in, and a session started in the callback is the
  callback's to end.
- `Cordial.with_service/3` and `/4` open a service for a callback and close
  the channel even if the callback raises, throws or exits. A session
  target stays open.

### Changed

- **Breaking** — The Lockdown worker is removed, along with
  `Cordial.Lockdown.open/2`, `start_link/1`, `child_spec/1`, `phase/2` and
  `stop/2`, and the `:name`, `:owner`, `:supervisor` and `:codec` options.
  Use `connect/2` and `close/1`, and hold the value in a process of your
  own. The socket closes when its owner exits.
- **Breaking** — `Cordial.Lockdown.start_session/2` returns
  `{:ok, session}`. Use the session from then on and stop using the
  connection. A rejected `StartSession` leaves the connection usable.
- **Breaking** — `Cordial.with_session/3` accepts only a device or UDID
  and passes a `Cordial.Session` to the callback. `Cordial.open_service/3`,
  `Cordial.with_service/4`, Diagnostics and Syslog take a session where
  they took a PID or name. PIDs and names raise `ArgumentError`. An
  unauthenticated connection returns a `:not_authenticated` error.
- **Breaking** — `Cordial.Lockdown.stop_session/2` always closes the
  socket, including after a plaintext session. Connect again to
  authenticate again.
- **Breaking** — Lockdown requests run in the calling process, one at a
  time. A device error leaves the value usable. A timeout once the request
  is being written, a transport failure, a malformed frame or a reply
  nobody asked for closes the socket, and later requests return a `:closed`
  error.
- **Breaking** — A connection holds no credentials, so `connect/2` and
  `with_connection/3` reject `:pair_record`. Pass it to `start_session/2`
  or the pairing call. `pair/2` on a connection requires it.
  `validate_pair/2` and `unpair/2` look the record up when it is omitted.
- **Breaking** — Public Cordial operations now raise `ArgumentError` for
  unknown keys, malformed option lists and invalid option values. Check
  spellings and pass only options supported by the operation. The first
  occurrence of a duplicate key wins. An operation given a session rejects
  setup options. Only Syslog accepts `:supervisor`, for its own worker.
- **Breaking** — Wherever `:pair_record` is accepted, pass a plain map
  or `Cordial.Transport.PairRecord`. Service calls on a session no longer
  forward raw `:ssl` options or other opaque credentials. Omit the option
  or pass `nil` to use the session's record.
- **Breaking** — Diagnostics and Syslog no longer forward undocumented
  Lockdown setup options. To customize session setup, use
  `Cordial.with_session/3` and pass the session to the service operation.
- Discovered devices and Monitor attachments now reuse their original
  usbmuxd endpoint and transport. Conflicting options raise `ArgumentError`.
- Keep live resources on the BEAM node that created them. Cross-node reuse
  is unsupported. Remote usbmuxd over TCP remains supported.
- `Cordial.Lockdown.start_session/2` raises `ArgumentError` for an endpoint
  or transport that conflicts with the connection.
- Custom supervisors for Syslog must be local. A remote supervisor returns
  an `:invalid_target` error when the worker starts.
- Connections and sessions are not guaranteed to survive a hot code
  upgrade of Cordial. Close them before upgrading.

### Fixed

- `Cordial.Lockdown.start_service/3` and `Cordial.open_service/3` return
  `:invalid_frame` when a device reports port zero. No service tunnel opens.
- TLS setup exceptions close the new service tunnel and leave the session
  open.
- `Cordial.with_session/3` closes its connection even when session setup
  raises. Automatic pair record lookup returns `:invalid_udid` for a missing
  or unusable device UDID. ID-only devices still work with explicit
  credentials.
- Route validation uses the first `:endpoint` and `:transport` values,
  consistent with connection setup.
- Lockdown requests count encoding, writes and the TLS upgrade against the
  caller's timeout. A request that expires before anything is written
  leaves the connection usable. A reply that arrives after the timeout is
  a timeout.
