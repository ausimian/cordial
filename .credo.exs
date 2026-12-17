# Credo configuration for Cordial.
#
# Lynx-verified Layer 1/2 modules and the Lynx FakeTransport harness intentionally
# keep flat inline guards and explicit `cond`/`case` structure so Lean 4 proofs
# in `laws/postlude/` stay tractable and stable. Exclude only those files from
# cyclomatic-complexity and nesting checks while enforcing strict defaults
# everywhere else.
lynx_verified_files = [
  "lib/cordial/wire/mux_frame.ex",
  "lib/cordial/server/lockdown_conn.ex",
  "lib/cordial/server/monitor.ex",
  "lib/cordial/server/syslog.ex",
  "test/support/fake_transport.ex"
]

%{
  configs: [
    %{
      name: "default",
      strict: true,
      checks: %{
        extra: [
          {Credo.Check.Refactor.CyclomaticComplexity, [files: %{excluded: lynx_verified_files}]},
          {Credo.Check.Refactor.Nesting, [files: %{excluded: lynx_verified_files}]}
        ]
      }
    }
  ]
}
