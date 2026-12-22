import QuadraticTwists.RankTheoremFree

/-!
Record of 2026-12-21: Proposition 21.2.  The two harmonic limits in the
monomial form the rest of §21 consumes, with all four obligations of
§21.1 supplied, and the identification of the mixed limit with the
displayed expression.
-/

open QuadraticTwists QuadraticTwists.Arithmetic
open QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile

#check @moments_free
#check @harmonic_modes
#check @first_all
#check @first_coefficients_hold
#check @mixed_coefficients_hold
#check @mixed_all_free
#check @Residue.identify
#check @Residue.conditional_rank

#print axioms moments_free
#print axioms harmonic_modes
#print axioms first_all
#print axioms first_coefficients_hold
#print axioms mixed_coefficients_hold
#print axioms mixed_all_free
#print axioms Residue.identify
#print axioms Residue.conditional_rank
