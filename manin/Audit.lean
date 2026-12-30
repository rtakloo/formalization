import Manin
import Lean.Util.CollectAxioms

/- Enumerate imported project declarations, including generated ones. Use the
kernel environment for transitive axioms. Public statements are listed below
to make the remaining ordinary hypotheses visible in the report. -/
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut roots := #[]
  for (n, _) in env.constants do
    if let some i := env.getModuleIdxFor? n then
      if (`Manin).isPrefixOf env.header.moduleNames[i]! then
        roots := roots.push n
  if roots.isEmpty then throwError "No Manin declarations found"
  let (_, s) := ((roots.forM CollectAxioms.collect).run env).run {}
  for a in s.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected axiom {a}"
  logInfo m!"Audited {roots.size} declarations. Axioms {s.axioms}"

#check Manin.isCompact_dualSlice
#check Manin.count_asymptotic_of_formula5
#check Manin.formula5_of_truncation
#check Manin.count_asymptotic_of_truncation
#print axioms Manin.count_asymptotic_of_truncation
#print axioms Manin.isCompact_dualSlice
#check Manin.formula5_of_intervalTests_and_boxes
#check Manin.count_asymptotic_of_intervalTests_and_boxes
#print axioms Manin.count_asymptotic_of_intervalTests_and_boxes
