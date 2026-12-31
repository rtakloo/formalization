import Manin.RayAligned

/-! A uniformizer idèle away from the modulus lies in the
modulus subgroup and its ideal has exponent +1 at that prime. -/
namespace Manin
open NumberField IsDedekindDomain
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}

theorem ray_uniformizer_aligned (P : PrimeAway q) {x : NarrowIdele K}
    (h : NarrowUniformizer P x) : RayAligned q x := by
  constructor
  · intro v
    rw [h.1,map_one]
    exact zero_lt_one
  · intro v n hn hd
    have hne : v ≠ narrowPlace P := by
      rintro rfl
      exact P.property.2 ((dvd_pow_self _ hn.ne').trans hd)
    rw [h.2.2 v hne,sub_self,map_zero]
    exact WithZero.zero_le _

theorem ray_uniformizer_count (P : PrimeAway q) {x : NarrowIdele K} (h : NarrowUniformizer P x)
    (v : HeightOneSpectrum (𝓞 K)) :
    Valued.v (x.val.2 v) = Multiplicative.ofAdd (-(FractionalIdeal.count K v
      ((primeToIdealOfPrime P).val : FractionalIdeal (𝓞 K)⁰ K))) := by
  change Valued.v (x.val.2 v) = Multiplicative.ofAdd (-(FractionalIdeal.count K v
    ((narrowPlace P).asIdeal : FractionalIdeal (𝓞 K)⁰ K)))
  by_cases he : v = narrowPlace P
  · subst v
    rw [FractionalIdeal.count_self]
    exact h.2.1
  rw [FractionalIdeal.count_maximal_coprime K v (Ne.symm he),neg_zero,ofAdd_zero,
    WithZero.coe_one,h.2.2 v he,map_one]

end Manin
