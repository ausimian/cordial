### Changed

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

- `Cordial.Lockdown.start_service/3` and `Cordial.open_service/3` return
  `:invalid_frame` when a device reports port zero. No service tunnel opens.
- Failed Lockdown socket handoffs release the worker and socket. TLS setup
  exceptions close the new service tunnel and leave borrowed sessions open.
- Ephemeral Lockdown connections close even when session setup raises.
  Automatic pair record lookup returns `:invalid_udid` for a missing or
  unusable device UDID. ID-only devices still work with explicit credentials.
- Route validation uses the first `:endpoint` and `:transport` values,
  consistent with connection setup.
- Lockdown calls now count mailbox delay, queueing, encoding, writes and
  TLS setup against the caller's timeout. Unsent requests can expire
  without closing the connection. A timed-out write closes it so a late
  reply cannot reach the next caller.
