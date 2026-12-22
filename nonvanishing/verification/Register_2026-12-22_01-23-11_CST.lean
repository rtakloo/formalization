import QuadraticTwists

/-! Verification record: the eleven register claims that gained coverage
checks on 22 December 2026, whose premises had been invisible to the
audit.  Their hypotheses are what `docs/Premises.tex` now records. -/
open QuadraticTwists QuadraticTwists.Arithmetic

#check @ClassicalFour.lemma_4_1
#check @Scaled.support
#check @Scaled.covered
#check @Residue.identify
#check @Residue.conditional_rank
#check @General.intersection_limit
#check @Arithmetic.Large.theorem20_4
#check @Arithmetic.Large.theorem20_5
#check @Arithmetic.VariableList.small_products
#check @Exceptions.ListCharacters.Batch.theorem_20_1
#check @Exceptions.ListCharacters.Batch.corollary_20_2

#print axioms Exceptions.ListCharacters.Batch.theorem_20_1
#print axioms Exceptions.ListCharacters.Batch.corollary_20_2
#print axioms Arithmetic.Large.theorem20_4
#print axioms Residue.conditional_rank
