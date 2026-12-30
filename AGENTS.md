# Cordial contributor instructions

## Commit attribution

This repository overrides the shared AI co-author rule. Reserve
`Co-Authored-By:` for human co-authors. For AI contributions, use
`Assisted-By:` in the final trailer block, separated from the commit body
by a blank line.

- Record the agent and actual model version, including the tier when known.
  If the model is unknown, use the agent name alone. Omit AI email addresses.
- Include each distinct agent and model once per commit. When amending or
  squashing, preserve human credits and distinct AI credits. Check the final
  message for duplicate trailers and convert any AI co-author lines to
  `Assisted-By:`.

Example commit message

```text
fix: close the channel when a request times out

Assisted-By: Codex GPT-6
```

## Development and verification

- Work on a branch and open a pull request for changes to `main`. Use
  Conventional Commits with an imperative lowercase description and a
  subject of at most 72 characters.
- Keep wire framing and state machines pure. Keep dependencies acyclic
  across layers. See [the verification plan](LYNX_PROOF_PLAN.md) for layer
  boundaries and [the API design](API_DESIGN.md) for public interfaces.
- Run `mix precommit` before committing. It checks formatting without
  rewriting files and runs ExUnit. Lynx laws run separately.
- When changing verified behaviour or layer dependencies, run the affected
  laws or run the full suite with `mix test.laws`. For example, check layer
  boundaries with `mix test.laws laws/layer_dependencies_laws_test.exs`.
  See [Development](README.md#development) for setup.

## Distributed Erlang and Resource Ownership

Cordial is intentionally a node-local library.

- Device attachments, Lockdown sessions, channels and service
  workers belong to the BEAM instance that created them.
- Do not implement transparent cross-node resource reuse.
- Do not introduce node-name comparisons, hostname resolution or
  loopback detection to accommodate distributed callers.
- Preserve support for remote usbmuxd endpoints over TCP.
- Serialising live resources or moving them between nodes is unsupported.
  Use a UDID for fresh discovery on another node.
- Test ownership and route selection locally. Keep distributed Erlang
  and RPC infrastructure out of the test suite.
- Keep resource ownership and lifecycle management explicit.
- Discuss any proposed expansion of distributed Erlang support
  before implementing it.
