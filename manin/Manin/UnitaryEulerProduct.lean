import Manin.UnitaryRestore
import Mathlib.Analysis.Normed.Group.Tannery

/-! A09. Recover the Euler product by deleting every finite subset of
the allowed primes. In the limit, only the unit ideal contributes. -/

namespace Manin

open NumberField UniqueFactorizationMonoid Filter Topology
open scoped nonZeroDivisors Classical

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}

private theorem allowed_prime_divisor (I : PrimeToIdeal q) (hi : I.val ≠ 1) :
    ∃ P : PrimeAway q, P.val ∣ I.val := by
  by_contra! h
  have hr : IsRelPrime I.val I.val := by
    apply (isRelPrime_iff_no_prime_factors I.property.1).mpr
    intro p hp _ hprime
    have hn : ¬ p ∣ q.val := fun hd => hprime.not_unit (I.property.2.isUnit_of_dvd' hp hd)
    exact h ⟨p, hprime, hn⟩ hp
  exact hi (isUnit_iff_eq_one.mp (hr dvd_rfl dvd_rfl))

private theorem deletion_limit (f : PrimeToIdeal q → ℂ) (hm : IdealMultiplicative f)
    {L : ℂ} (hs : HasSum f L) :
    Tendsto (fun T : Finset (PrimeAway q) =>
      (∏ P ∈ T, (1 - f (primeToIdealOfPrime P))) * L) atTop (𝓝 1) := by
  let e : PrimeToIdeal q := ⟨1, one_ne_zero, isCoprime_one_left⟩
  let g (T : Finset (PrimeAway q)) (I : PrimeToIdeal q) :=
    if ∀ P ∈ T, ¬ P.val ∣ I.val then f I else 0
  have hpoint (I : PrimeToIdeal q) :
      Tendsto (fun T => g T I) atTop (𝓝 (if I = e then (1 : ℂ) else 0)) := by
    apply tendsto_const_nhds.congr'
    by_cases hi : I = e
    · subst I
      refine Eventually.of_forall fun T => ?_
      have he : ∀ P ∈ T, ¬ P.val ∣ e.val :=
        fun P _ hd => P.property.1.not_unit (isUnit_of_dvd_one hd)
      simp only [g, if_true, if_pos he, hm.1 e rfl]
    · obtain ⟨P, hp⟩ := allowed_prime_divisor I (fun h => hi (Subtype.ext h))
      filter_upwards [eventually_ge_atTop ({P} : Finset (PrimeAway q))] with T hT
      have hP : P ∈ T := hT (Finset.mem_singleton_self P)
      simp only [g, if_neg hi, if_neg (show ¬ (∀ Q ∈ T, ¬ Q.val ∣ I.val) from fun h => h P hP hp)]
  have hb : ∀ᶠ T in atTop, ∀ I, ‖g T I‖ ≤ ‖f I‖ := by
    refine Eventually.of_forall fun T I => ?_
    unfold g
    split
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  have ht := tendsto_tsum_of_dominated_convergence (f := g)
    (g := fun I => if I = e then (1 : ℂ) else 0) hs.summable.norm hpoint hb
  rw [tsum_ite_eq] at ht
  exact ht.congr' (Eventually.of_forall fun T => (unitary_delete f hm hs T).tsum_eq)

/-- The unordered Euler product over the primes outside q equals the
ordinary series on the exact ideal family, without a conductor enlargement. -/
theorem unitary_euler_product {χ : NarrowIdele K →* ℂ} (hz : UnitaryFullZeta K)
    (hn : ∀ x, ‖χ x‖ = 1) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun P : PrimeAway q => (1 - narrowIdealWeight χ (primeToIdealOfPrime P) *
      (idealNorm (primeToIdealOfPrime P) : ℂ) ^ (-s))⁻¹) (unitarySeries q χ s) := by
  let f := fun I : PrimeToIdeal q => narrowIdealWeight χ I * (idealNorm I : ℂ) ^ (-s)
  have hm : IdealMultiplicative f := by
    have hw := unitary_weight_multiplicative (q := q) χ
    have hp := unitary_norm_term_mul (q := q) s
    constructor
    · intro I hi
      exact (congrArg₂ (· * ·) (hw.1 I hi) (hp.1 I hi)).trans (one_mul _)
    · intro I J L hl
      exact (congrArg₂ (· * ·) (hw.2 I J L hl) (hp.2 I J L hl)).trans (mul_mul_mul_comm _ _ _ _)
  have hd := deletion_limit f hm (unitary_series_sum q hz hn hs)
  have hne : unitarySeries q χ s ≠ 0 := by
    intro he
    simp only [he, mul_zero] at hd
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hd)
  have ht := (tendsto_const_nhds (x := unitarySeries q χ s)).div hd one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  refine Eventually.of_forall fun T => ?_
  simp only [Pi.div_apply, div_mul_cancel_right₀ hne, Finset.prod_inv_distrib, f]

end Manin
