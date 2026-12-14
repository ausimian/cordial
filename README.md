# Cordial

An Elixir/OTP library for controlling iOS devices via `usbmuxd` and `lockdownd`, backed by ExUnit tests and Lean 4 formal proofs via [Lynx](https://github.com/josevalim/lynx) and Apple Property List encoding/decoding via [Pealist](https://github.com/ausimian/pealist).

> **Work in progress:** Layer 0 types and Layer 1 pure wire framing & Sans-I/O state machines (with Lean 4 kernel-verified laws) are implemented; Layer 2 (`GenServer`s + `server_law`s) and Layer 3 (socket transport + public API) are next.

## Design & Verification Docs

- [API_DESIGN.md](./API_DESIGN.md) — Top-level Elixir/OTP API specification (discovery, opt-in `Monitor`, `Lockdown`, `Channel`, `Diagnostics`, `Syslog`, and future iOS 17.4+ RSD tunnels via `CoreDeviceProxy`).
- [LYNX_PROOF_PLAN.md](./LYNX_PROOF_PLAN.md) — Strictly acyclic layered architecture and formal verification plan across `pure` laws and `server_law`s.

## Development

```sh
# Standard Elixir tests (no Lean installation required)
mix deps.get
mix test

# Kernel-checked Lean 4 laws via Lynx (requires Lean 4 via elan)
MIX_ENV=laws mix deps.get
mix test.laws

# Refresh Lake builds for VS Code Lean 4 LSP / Infoview in laws/postlude/*
mix laws.ide
```
