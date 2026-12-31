import Manin.UnitaryZeta

/-! A08. Restricting to a smaller family of ideals does not change their
weights. A uniformizer chosen for the larger modulus is also a uniformizer
at the same prime for the smaller modulus. -/

namespace Manin

open NumberField
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {q Q : (Ideal (𝓞 K))⁰}

theorem unitary_nested_unramified (h : UnitaryNested q Q) {χ : NarrowIdele K →* ℂ}
    (hu : NarrowUnramified q χ) : NarrowUnramified Q χ :=
  fun v hv => hu v (fun hd => hv (h v.asIdeal v.prime hd))

private theorem nested_weight_prime (h : UnitaryNested q Q) {χ : NarrowIdele K →* ℂ}
    (hu : NarrowUnramified q χ) (P : PrimeAway Q) :
    narrowIdealWeight χ (unitaryRestrict h (primeToIdealOfPrime P)) =
      narrowIdealWeight χ (primeToIdealOfPrime P) := by
  let R : PrimeAway q :=
    ⟨P.val, P.property.1, fun hd => P.property.2 (h P.val P.property.1 hd)⟩
  have he : unitaryRestrict h (primeToIdealOfPrime P) = primeToIdealOfPrime R := by
    exact Subtype.ext (unitaryRestrict_val h (primeToIdealOfPrime P))
  obtain ⟨x, hx⟩ := narrow_uniformizer_exists P
  have hr : NarrowUniformizer R x := hx
  rw [he, unitary_weight_prime hu hr, unitary_weight_prime (unitary_nested_unramified h hu) hx]

theorem unitary_nested_weight (h : UnitaryNested q Q) {χ : NarrowIdele K →* ℂ}
    (hu : NarrowUnramified q χ) (I : PrimeToIdeal Q) :
    narrowIdealWeight χ (unitaryRestrict h I) = narrowIdealWeight χ I := by
  have hm : IdealMultiplicative (fun J : PrimeToIdeal Q =>
      narrowIdealWeight χ (unitaryRestrict h J)) := by
    constructor
    · intro J hJ
      exact (unitary_weight_multiplicative χ).1 (unitaryRestrict h J)
        ((unitaryRestrict_val h J).trans hJ)
    · intro A B C hC
      apply (unitary_weight_multiplicative χ).2
      rw [unitaryRestrict_val, unitaryRestrict_val, unitaryRestrict_val, hC]
  refine (idealMultiplicative_eq_prod hm I).trans (Eq.trans ?_
    (idealMultiplicative_eq_prod (unitary_weight_multiplicative χ) I).symm)
  apply Finsupp.prod_congr
  intro P _
  exact congrArg (fun z : ℂ => z ^ (idealExponentEquiv Q I) P) (nested_weight_prime h hu P)

end Manin
