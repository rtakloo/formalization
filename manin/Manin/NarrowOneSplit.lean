import Manin.DegreeOneSplit

/-! The degree-one splitting result from Section 6 supplies
the cardinality used in the arithmetic comparison. -/

namespace Manin

open IsDedekindDomain
open scoped NumberField

/-- There is precisely one prime above every rational prime, including those
removed by the finite set of exceptional places. -/
theorem narrowOne_split (K : Type*) [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 1) {p : ℕ} (hp : p.Prime) :
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 1 := by
  exact (degree_one_split K hd hp).trans hd

end Manin
