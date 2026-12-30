import Manin
import Lean.Util.CollectAxioms
import Lean.DeclarationRange
import Lean.ProjFns

/- Enumerate imported project declarations, including generated ones. Use the
kernel environment for transitive axioms. Public statements are listed below
to make the remaining ordinary hypotheses visible in the report. -/
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut thms : Array String := #[]
  for m in env.header.moduleNames, md in env.header.moduleData do
    if (`Manin).isPrefixOf m then
      roots := roots ++ md.constNames
      for ci in md.constants do
        if let .thmInfo info := ci then
          let n := info.name
          if !isPrivateName n && !env.isProjectionFn n && (← findDeclarationRangesCore? n).isSome then
            thms := thms.push n.toString
  let mut expected : Array String := #[]
  for line in (← IO.FS.readFile "Dependencies.tsv").splitOn "\n" do
    let cols := line.splitOn "\t"
    if cols[2]? == some "checked" then expected := expected.push cols[4]!
  let extra := thms.filter fun n => !expected.contains n
  let missing := expected.filter fun n => !thms.contains n
  unless extra.isEmpty && missing.isEmpty do
    throwError "Unexpected theorem names {extra}, missing registered proofs {missing}"
  logInfo m!"Matched {thms.size} public theorem names to the register"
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
#check Manin.formula5_of_comparison
#check Manin.count_and_closure_of_formula5
#print axioms Manin.count_and_closure_of_formula5
#check Manin.jointLimit_of_chart
#print axioms Manin.jointLimit_of_chart
#check Manin.sectionFour_of_localizedMeasures
#print axioms Manin.sectionFour_of_localizedMeasures
#check Manin.count_upper_of_smoothing
#check Manin.sectionFour_of_vagueProducts
#print axioms Manin.sectionFour_of_vagueProducts
#check Manin.vagueProducts_of_translated
#print axioms Manin.vagueProducts_of_translated
#check Manin.sectionFour_of_translated
#check Manin.sectionFour_of_translated_and_smoothing
#print axioms Manin.sectionFour_of_translated_and_smoothing
#check Manin.sectionFour_of_generators
#print axioms Manin.sectionFour_of_generators
#check Manin.translatedAlong_of_family
#check Manin.formula4Along_of_translated
#check Manin.moving_and_compact_of_comparison
#check Manin.commonLimits_of_comparison
#print Manin.CommonLimits
#print axioms Manin.moving_and_compact_of_comparison
#print axioms Manin.commonLimits_of_comparison
#check Manin.tendsto_jointSum
#check Manin.translatedAlong_of_metricShift
#check Manin.commonLimits_of_shiftedComparison
#check Manin.movingFormula4_of_shiftedComparison
#print Manin.MetricShift
#print axioms Manin.commonLimits_of_shiftedComparison
#print axioms Manin.movingFormula4_of_shiftedComparison
