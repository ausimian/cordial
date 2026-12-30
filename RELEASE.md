### Added

- The API design guide explains how to reuse a borrowed Lockdown worker
  across calls and when a session can change on the same PID.
- `Cordial.Lockdown.with_connection/2` and `/3` open a fresh connection
  for inspection or pairing and close it when the callback finishes.
  Authentication is opt-in.
- `Cordial.with_service/3` and `/4` open a service for a callback and close
  the channel even if the callback raises, throws or exits. Borrowed
  Lockdown sessions stay open.

### Changed

- **Breaking** — Public Cordial operations now raise `ArgumentError` for
  unknown keys, malformed option lists and invalid option values. Check
  spellings and pass only options supported by the operation. The first
  occurrence of a duplicate key wins. Borrowed sessions reject setup
  options. Syslog still accepts `:supervisor` for its own worker.
- **Breaking** — Wherever `:pair_record` is accepted, pass a plain map
  or `Cordial.Transport.PairRecord`.
  Service calls on borrowed sessions no longer forward raw `:ssl` options
  or other opaque credentials. Omit the option or pass `nil` to use the
  usual lookup or cached record.
- **Breaking** — `Cordial.Lockdown.start_link/1` requires exactly one
  non-nil `:device` or `:udid`. A string target must be non-empty UTF-8.
  Diagnostics and Syslog no longer forward undocumented Lockdown setup
  options. To customize session setup, use `Cordial.with_session/3` and
  pass the session to the service operation.
- **Breaking** — `Cordial.Lockdown.start_link/1` initiates connection setup
  and returns before the connection is ready. Supervised restarts also
  connect automatically. Use `Cordial.Lockdown.await_ready/1` before making
  requests, or `open/2` to receive setup errors synchronously.
- **Breaking** — On a `Cordial.Lockdown` worker, `LockdownConn.meta/2`
  returns only the device and route, and `put_meta/3` rejects replacements.
  Pass credentials to `open/2` or `start_session/2`. Standalone
  `LockdownConn` processes still support opaque metadata.
- Lockdown queries and `StopSession` skip an extra worker call.
  `Pair`, `ValidatePair` and `Unpair` filter cached records inside the
  worker. TLS services request cached credentials only after
  `StartService` confirms that TLS is required.
- Lockdown now opens and activates sockets in the worker. Custom transports
  no longer need to transfer the socket from the caller. Exceptions in
  their setup callbacks crash the worker. `open/2` reports `:closed` in
  that case.
- Discovered devices and Monitor attachments now reuse their original
  usbmuxd endpoint and transport. Conflicting options raise `ArgumentError`.
- Keep live resources on the BEAM node that created them. Cross-node reuse
  is unsupported. Lockdown calls reject remote server references with
  `:invalid_target`. Remote usbmuxd over TCP remains supported.
- `Cordial.with_session/3` passes the resolved local PID to the callback
  even when given a registered name.
- `Cordial.Lockdown.start_session/2` raises `ArgumentError` for an endpoint
  or transport that conflicts with the connection. `Cordial.Lockdown.stop/2`
  returns an `:invalid_target` error for a remote worker.
- Custom supervisors for Lockdown and Syslog must be local. A remote
  supervisor returns an `:invalid_target` error when the worker starts.

### Fixed

- Lockdown keeps pair records out of supervisor startup errors and
  printed child specifications. Lockdown worker status shows the phase
  and omits cached credentials and request contents. OTP can still log
  stack traces separately if a custom transport raises.

- A slow usbmuxd endpoint no longer holds up other children during linked
  startup. Synchronous usbmuxd replies can still block the individual worker.
- `Cordial.Lockdown.start_service/3` and `Cordial.open_service/3` return
  `:invalid_frame` when a device reports port zero. No service tunnel opens.
- TLS setup exceptions close the new service tunnel and leave borrowed sessions open.
- Ephemeral Lockdown connections close even when session setup raises.
  Automatic pair record lookup returns `:invalid_udid` for a missing or
  unusable device UDID. ID-only devices still work with explicit credentials.
- Route validation uses the first `:endpoint` and `:transport` values,
  consistent with connection setup.
- Lockdown calls now count mailbox delay, queueing, encoding, writes and
  TLS setup against the caller's timeout. Unsent requests can expire
  without closing the connection. A timed-out write closes it so a late
  reply cannot reach the next caller.
