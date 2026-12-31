import Manin.NarrowDenominator
import Manin.FieldCounts
import Manin.DeletedPrimes

/-! Lemma 3.3, Step 1. Specialize [37, Theorem 1] to the actual
narrow quotient, with the full zeta residue before removing any primes. -/

namespace Manin

open Filter Topology MeasureTheory
open scoped NumberField nonZeroDivisors Classical

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}

/-- All nonzero integral ideals, including those meeting the modulus. -/
noncomputable def fullZetaScaled (K : Type) [Field K] [NumberField K] (s : ℝ) : ℝ :=
  (s - 1) * ∑' I : (Ideal (𝓞 K))⁰, ((Ideal.absNorm I.val : ℝ) ^ s)⁻¹

noncomputable def fullZetaResidue (K : Type) [Field K] [NumberField K] : ℝ :=
  limUnder (𝓝[>] (1 : ℝ)) (fullZetaScaled K)

noncomputable local instance narrowFintype (q : (Ideal (𝓞 K))⁰) :
    Fintype (NarrowClass q) := Fintype.ofFinite _

/-- The class of J specified directly by the principal ratio at all places. -/
def InNarrowRay (I J : PrimeToIdeal q) : Prop :=
  ∃ x : Kˣ, NarrowLocal q x ∧
    FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K) * J.val =
      (I.val : FractionalIdeal (𝓞 K)⁰ K)

theorem narrow_window (J : PrimeToIdeal q) (X : ℝ) :
    ((normWindow q X).filter fun I => narrowClass I = narrowClass J) =
      ((normWindow q X).filter fun I => InNarrowRay I J) := by
  apply Finset.filter_congr
  intro I _
  exact narrowClass_eq_iff_local

/-- The fixed-field consequence of Gun–Ramaré–Sivaraman, Theorem 1.
The residue is understood in the sense of §2.2. The constants are
chosen before the ray class and real cutoff. -/
def NarrowGRS (q : (Ideal (𝓞 K))⁰) : Prop :=
  2 ≤ Module.finrank ℚ K →
  ∃ α : ℝ, Tendsto (fullZetaScaled K) (𝓝[>] (1 : ℝ)) (𝓝 α) ∧
    ∃ C D : ℝ, ∀ J : PrimeToIdeal q, ∀ X : ℝ, 1 ≤ X →
      |(((normWindow q X).filter fun I => InNarrowRay I J).card : ℝ) -
        α * (Nat.card (𝓞 K ⧸ q.val)ˣ : ℝ) / Nat.card (NarrowClass q) *
          (X / Ideal.absNorm q.val)| ≤
        C * (X / (Ideal.absNorm q.val : ℝ)) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) + D

theorem narrow_residue_limit (hn : 2 ≤ Module.finrank ℚ K) (h : NarrowGRS q) :
    Tendsto (fullZetaScaled K) (𝓝[>] (1 : ℝ)) (𝓝 (fullZetaResidue K)) := by
  obtain ⟨α, ha, _⟩ := h hn
  rwa [fullZetaResidue, ha.limUnder_eq]

theorem narrow_estimate (hn : 2 ≤ Module.finrank ℚ K) (h : NarrowGRS q) :
    RayClassEstimate q narrowClass (fullZetaResidue K) := by
  obtain ⟨α, ha, C, D, hb⟩ := h hn
  refine ⟨|C|, |D|, abs_nonneg _, abs_nonneg _, fun j X hX => ?_⟩
  obtain ⟨J, rfl⟩ := narrowClass_surjective q j
  rw [narrow_window, fullZetaResidue, ha.limUnder_eq, ← Nat.card_eq_fintype_card]
  have hx : 0 ≤ X := zero_le_one.trans hX
  exact (hb J X hX).trans (add_le_add
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (by positivity) _))
    (le_abs_self D))

theorem narrow_field_input (hn : 2 ≤ Module.finrank ℚ K) (h : NarrowGRS q) :
    FieldCountInput q (fullZetaResidue K) :=
  Or.inr ⟨hn, NarrowClass q, inferInstance, inferInstance, inferInstance,
    narrowClass, narrow_estimate hn h⟩

theorem narrow_field_count (hn : 2 ≤ Module.finrank ℚ K) (h : NarrowGRS q) :
    Tendsto (fun X : ℝ => ((normWindow q X).card : ℝ) / X) atTop
      (𝓝 (rayResidue q (fullZetaResidue K))) :=
  tendsto_field_count (narrow_field_input hn h)

theorem narrow_character_mean (hn : 2 ≤ Module.finrank ℚ K) (h : NarrowGRS q)
    {χ : NarrowClass q →* ℂ} (hχ : χ ≠ 1) :
    Tendsto (fun X : ℝ => (∑ I ∈ normWindow q X, χ (narrowClass I)) / (X : ℂ))
      atTop (𝓝 0) :=
  tendsto_ray_class_nontrivial (rayClassCount_of_estimate hn (narrow_estimate hn h)) hχ

theorem narrow_deleted_series (hn : 2 ≤ Module.finrank ℚ K) (h : NarrowGRS q)
    {S : Finset (Ideal (𝓞 K))} (hs : ∀ p, p ∈ S ↔ Prime p ∧ p ∣ q.val)
    (χ : NarrowClass q →* ℂ) [Decidable (χ = 1)]
    {ψ : ℝ → ℂ} (hc : Continuous ψ) (hk : HasCompactSupport ψ) :
    Tendsto (fun t : ℝ => ∑' I : PrimeToIdeal q,
      χ (narrowClass I) / (idealNorm I : ℂ) * ψ (Real.log (idealNorm I) - t))
      atTop (𝓝 ((if χ = 1 then ((fullZetaResidue K *
        ∏ p ∈ S, (1 - (Ideal.absNorm p : ℝ)⁻¹) : ℝ) : ℂ) else 0) * ∫ x, ψ x)) :=
  tendsto_deleted_prime_series hn hs (narrow_estimate hn h) χ hc hk

end Manin
