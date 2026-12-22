import QuadraticTwists
import Lean.Util.CollectAxioms
/- This cross-check enumerates the edges traversed by the axiom collector
in Lean 4.19.0. See Lean/Util/CollectAxioms.lean, Leonardo de Moura,
Copyright 2020 Microsoft Corporation, Apache License 2.0. -/
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let some filename ← IO.getEnv "QUADRATIC_PROOF_GRAPH" | throwError "Set QUADRATIC_PROOF_GRAPH"
  let out ← IO.FS.Handle.mk filename .write
  let mut roots := #[]
  for (n,ci) in env.constants do
    if let some i := env.getModuleIdxFor? n then
      if env.header.moduleNames[i]!.toString.startsWith "QuadraticTwists." then
        if let .thmInfo _ := ci then
          roots := roots.push n
          out.putStrLn s!"root\t{n}"
  let (_, s) := ((roots.forM CollectAxioms.collect).run env).run {}
  let kernel := env.checked.get
  for a in s.axioms do
    out.putStrLn s!"axiom\t{a}"
  for n in s.visited do
    let some ci := kernel.find? n | throwError "Unknown name {n}"
    let deps := match ci with
      | .axiomInfo _ | .quotInfo _ => #[]
      | .inductInfo i => i.type.getUsedConstants ++ i.ctors.toArray
      | _ => ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
    out.putStrLn s!"dep\t{n}\t{String.intercalate "\t" (deps.toList.map Name.toString)}"
