import Manin.FiniteIdeleRow

/-! The local factor can use any uniformizer of order +1. Its ratio
with the selected representative is a single-place unit. -/
namespace Manin
open NumberField IsDedekindDomain
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}
    {χ : NarrowIdele K →* ℂ}

theorem finite_uniformizer_independent (hu : NarrowUnramified q χ) (P : PrimeAway q)
    {x y : NarrowIdele K} (hx : NarrowUniformizer P x) (hy : NarrowUniformizer P y) :
    χ x = χ y := by
  have h₀ : χ (x * y⁻¹) = 1 := by
    refine hu (narrowPlace P) P.property.2 _ ?_ ?_ ?_
    · have he := congrArg (fun z : AdeleRing (𝓞 K) K => z.1) y.val_inv
      change y.val.1 * y.inv.1 = 1 at he
      change x.val.1 * y.inv.1 = 1
      rw [hx.1]
      rwa [hy.1] at he
    · have he := congrArg (fun z : AdeleRing (𝓞 K) K => z.2 (narrowPlace P)) y.val_inv
      change y.val.2 (narrowPlace P) * y.inv.2 (narrowPlace P) = 1 at he
      change Valued.v (x.val.2 (narrowPlace P) * y.inv.2 (narrowPlace P)) = 1
      rw [map_mul,hx.2.1,← hy.2.1,← map_mul,he,map_one]
    · intro v hv
      have he := congrArg (fun z : AdeleRing (𝓞 K) K => z.2 v) y.val_inv
      change y.val.2 v * y.inv.2 v = 1 at he
      change x.val.2 v * y.inv.2 v = 1
      rw [hx.2.2 v hv]
      rwa [hy.2.2 v hv] at he
  calc
    χ x = χ ((x * y⁻¹) * y) := by rw [inv_mul_cancel_right]
    _ = χ y := by rw [map_mul,h₀,one_mul]

theorem finite_weight_uniformizer (hu : NarrowUnramified q χ) (P : PrimeAway q)
    {x : NarrowIdele K} (hx : NarrowUniformizer P x) :
    narrowIdealWeight χ (primeToIdealOfPrime P) = χ x := by
  rw [narrowIdealWeight_prime]
  exact finite_uniformizer_independent hu P (narrow_uniformizer_exists P).choose_spec hx

end Manin
