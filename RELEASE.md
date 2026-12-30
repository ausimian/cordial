### Changed

- Discovered devices and Monitor attachments now reuse their original
  usbmuxd endpoint and transport. Conflicting options raise `ArgumentError`.
- Remote BEAM devices and Lockdown sessions now return `:invalid_target`,
  including sessions using routable TCP endpoints. Run the whole operation
  on the owning node or pass a UDID for fresh discovery. Remote usbmuxd
  over TCP remains supported.
- `Cordial.with_session/3` passes the resolved local PID to the callback
  even when given a registered name.
- `Cordial.Lockdown.start_session/2` raises `ArgumentError` for an endpoint
  or transport that conflicts with the connection. `Cordial.Lockdown.stop/2`
  returns an `:invalid_target` error for a remote worker.
- Custom supervisors for Lockdown and Syslog must be local. A remote
  supervisor returns an `:invalid_target` error when the worker starts.
