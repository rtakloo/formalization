import Manin.SplitNorm
import Mathlib.Analysis.PSeries

/-! §6. A place over p outside the set of primes of degree one
has norm at least p². Bounded fibers control both resulting series. -/
namespace Manin
open IsDedekindDomain Filter Set
open scoped NumberField

variable {E : Type*} [Field E] [NumberField E]

theorem norm_eq_or_sq_le (v : HeightOneSpectrum (𝓞 E)) :
    Ideal.absNorm v.asIdeal = rationalPrimeBelow v ∨
    rationalPrimeBelow v ^ 2 ≤ Ideal.absNorm v.asIdeal := by
  let p := rationalPrimeBelow v
  let I := Ideal.span {(p : ℤ)}
  have hp : Nat.Prime p := rationalPrimeBelow_prime v
  haveI : I.IsMaximal := rational_span_maximal hp
  haveI : v.asIdeal.LiesOver I := ⟨span_rationalPrimeBelow v⟩
  have hI : Ideal.absNorm I = p := by
    have hn : Algebra.norm ℤ (p : ℤ) = (p : ℤ) := by
      simpa using (Algebra.norm_algebraMap_of_basis (Basis.singleton Unit ℤ) (p : ℤ))
    rw [show I = Ideal.span {(p : ℤ)} from rfl, Ideal.absNorm_span_singleton, hn, Int.natAbs_natCast]
  have hN : Ideal.absNorm v.asIdeal = Ideal.absNorm I ^ I.inertiaDeg v.asIdeal := by
    letI := Ideal.Quotient.field I
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Ideal.absNorm_apply,
      Submodule.cardQuot_apply, Ideal.inertiaDeg_algebraMap]
    exact Module.natCard_eq_pow_finrank
  rw [hN,hI]
  have h : 1 ≤ I.inertiaDeg v.asIdeal := Ideal.inertiaDeg_pos I v.asIdeal
  rcases h.eq_or_lt with he | hl
  · exact Or.inl (by rw [← he,pow_one])
  · exact Or.inr (Nat.pow_le_pow_right hp.pos hl)

theorem summable_primes_of_selection {Q : Set ℕ}
    (hs : Summable (fun p : Q => (p.val : ℝ)⁻¹))
    (hQ : ∀ᶠ p : ℕ in atTop, p.Prime →
      (∃ v : HeightOneSpectrum (𝓞 E), Ideal.absNorm v.asIdeal = p) → p ∈ Q) :
    Summable (fun v : HeightOneSpectrum (𝓞 E) => (Ideal.absNorm v.asIdeal : ℝ)⁻¹) := by
  classical
  let W := HeightOneSpectrum (𝓞 E)
  let p := fun v : W => rationalPrimeBelow v
  have hd : ∀ n, {v | p v = n}.encard ≤ Module.finrank ℚ E :=
    primeFiber_encard_le_finrank (K := E) (V := id) Function.injective_id
  let f := Q.indicator (fun n : ℕ => (n : ℝ)⁻¹)
  have hn (n) : 0 ≤ f n := by
    by_cases h : n ∈ Q
    · rw [show f n = (n : ℝ)⁻¹ from indicator_of_mem h _]
      positivity
    · simp [f,h]
  have h1 := summable_comp_bounded_fibers hd hn
    (show Summable f from summable_subtype_iff_indicator.mp hs)
  have h2 := summable_comp_bounded_fibers hd (f := fun n => ((n : ℝ)^2)⁻¹)
    (fun n => by positivity) (by simpa only [one_div] using (Real.summable_one_div_nat_pow.mpr (show (1 : ℕ) < 2 by decide)))
  have ht : Tendsto p cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Tendsto.cofinite_of_finite_preimage_singleton fun n => Set.finite_of_encard_le_coe (hd n)
  refine Summable.of_norm_bounded_eventually _ (h1.add h2) ?_
  filter_upwards [ht.eventually hQ] with v hv
  change ‖(Ideal.absNorm v.asIdeal : ℝ)⁻¹‖ ≤ f (p v) + ((p v : ℝ)^2)⁻¹
  rw [Real.norm_of_nonneg (by positivity)]
  rcases norm_eq_or_sq_le v with he | hge
  · have hmem := hv (rationalPrimeBelow_prime v) ⟨v,he⟩
    rw [he,show f (p v) = (p v : ℝ)⁻¹ from indicator_of_mem hmem _]
    exact le_add_of_nonneg_right (by positivity)
  · have hp : 0 < (p v : ℝ) := Nat.cast_pos.mpr (rationalPrimeBelow_prime v).pos
    have hge' : (p v : ℝ)^2 ≤ (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast hge
    refine le_trans ?_ (le_add_of_nonneg_left (hn _))
    simpa only [one_div] using one_div_le_one_div_of_le (pow_pos hp 2) hge'

end Manin
