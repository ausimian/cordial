module

public import Lynx
public import Lynx.Runner.Elab
public import Elixir.Cordial.Server.Monitor
public import Elixir.Cordial.MonitorLawCollector
public import Elixir.Cordial.MonitorLawsTest

@[expose] public section

namespace MonitorProofs

open Lean Elab Tactic

/-- Reusable tactic proof for `Cordial.Server.Monitor` bounded and unbounded
`server_law` checks at call depth 20, falling back to `lynx_counterexample` on
failure. -/
elab "monitor_check" : tactic => do
  let depthId := Lean.mkIdent `depth
  evalTactic (← `(tactic|
    first | lynx_check ($depthId:ident := 20) | lynx_counterexample ($depthId:ident := 20)))

/-- Empty subscription list never matches any `{pid, tag}`. -/
theorem has_subscription_nil (pid tag : Lynx.Term) :
    Elixir.Cordial.Server.Monitor.«has_subscription?/3» .nil pid tag =
      .ok Lynx.Term.false := by
  rfl

/-- Duplicate `{pid, tag}` at the head of the subscription list is always detected. -/
theorem has_subscription_head (pid tag mon_ref rest : Lynx.Term) :
    Elixir.Cordial.Server.Monitor.«has_subscription?/3»
        (.cons (.tuple #[pid, tag, mon_ref]) rest) pid tag =
      .ok Lynx.Term.true := by
  simp [Elixir.Cordial.Server.Monitor.«has_subscription?/3»,
    Erlang.erlang.«=:=/2», Erlang.erlang.«and/2», Lynx.Term.true]

/-- Unsubscribing from an empty subscription list returns `:not_found`. -/
theorem pop_subscription_nil (pid tag : Lynx.Term) :
    Elixir.Cordial.Server.Monitor.«pop_subscription/3» .nil pid tag =
      .ok (.atom "not_found") := by
  rfl

/-- Unsubscribing a matching head `{pid, tag, mon_ref}` yields `{:ok, mon_ref, rest}`. -/
theorem pop_subscription_head (pid tag mon_ref rest : Lynx.Term) :
    Elixir.Cordial.Server.Monitor.«pop_subscription/3»
        (.cons (.tuple #[pid, tag, mon_ref]) rest) pid tag =
      .ok (.tuple #[.atom "ok", mon_ref, rest]) := by
  simp [Elixir.Cordial.Server.Monitor.«pop_subscription/3»,
    Erlang.erlang.«=:=/2», Erlang.erlang.«and/2», Lynx.Term.true]

end MonitorProofs
