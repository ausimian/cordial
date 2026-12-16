module

public import Lynx
public import Lynx.Runner.Elab

@[expose] public section

namespace LockdownConnProofs

open Lean Elab Tactic

/-- Reusable tactic proof for `Cordial.Server.LockdownConn` bounded `server_law`
checks at call depth 24, falling back to `lynx_counterexample` on failure. -/
elab "lockdown_conn_check" : tactic => do
  let depthId := Lean.mkIdent `depth
  evalTactic (← `(tactic|
    first | lynx_check ($depthId:ident := 24) | lynx_counterexample ($depthId:ident := 24)))

end LockdownConnProofs
