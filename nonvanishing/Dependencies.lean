import QuadraticTwists
import Lean.Util.CollectAxioms

/-! Generate a dependency graph from the environment, including private
helpers. Use Lean's transitive axiom collector on all project theorems,
sharing the visited set. No names come from an allowlist of proofs. -/
open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let localDecl := fun (n : Name) => match env.getModuleIdxFor? n with
    | some i => env.header.moduleNames[i]!.toString.startsWith "QuadraticTwists."
    | none => false
  let mut roots := #[]
  for (n,ci) in env.constants do
    if localDecl n then
      let isProof := match ci with | .thmInfo _ => true | _ => false
      if isProof then roots := roots.push n
      let deps := (ci.type.getUsedConstants ++
        ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]).filter localDecl
      let ns := deps.toList.eraseDups.map Name.toString
      let kind := if isProof then "thm" else "def"
      IO.println s!"{kind}\t{n}\t{String.intercalate " " ns}"
  let (_, result) := ((roots.forM CollectAxioms.collect).run env).run {}
  for a in result.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected transitive axiom {a}"
  if roots.isEmpty then throwError "No project theorems found"
  IO.println s!"audit\t{roots.size}\t{result.axioms}"
