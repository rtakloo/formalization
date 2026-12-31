import Manin.BigSlabGrid
import Manin.RayTest

/-! Proposition 11.1. The lower corner of the orthant and the fixed
support of the translated test bound the transverse parameter uniformly
for every L ≥ 1, also in the case of one critical divisor. -/
namespace Manin
open MeasureTheory Set Filter

variable {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (e : (Fin (n+1) → ℝ) ≃L[ℝ] ((Fin n → ℝ) × ℝ))
    {ν : Measure Y} {u : Y → Fin (n+1) → ℝ} {φ : Y → ℂ}
    {q : ℝ → ℝ} {ρ : (Fin n → ℝ) → ℝ}

noncomputable def bigRayMean (ν : Measure Y) (u : Y → Fin (n+1) → ℝ)
    (φ : Y → ℂ) (q : ℝ → ℝ) (ρ : (Fin n → ℝ) → ℝ) (L : ℝ) (t : Fin n → ℝ) : ℂ :=
  ∫ y, φ y * (rayTest e q ρ (u y - L • e.symm (t,1)) : ℂ) ∂ν

theorem big_ray_norm_integral (hb : VolumeBoxBound ν u) (hu : Measurable u)
    (hφ : Measurable φ) (hC : ∃ C : ℝ, ∀ y, ‖φ y‖ ≤ C)
    (hq : Continuous q) (hk : HasCompactSupport q) (hρ : Continuous ρ) (hc : HasCompactSupport ρ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (L : ℝ) (t : Fin n → ℝ),
      Integrable (fun y => φ y * (rayTest e q ρ (u y - L • e.symm (t,1)) : ℂ)) ν ∧
      (∫ y, ‖φ y * (rayTest e q ρ (u y - L • e.symm (t,1)) : ℂ)‖ ∂ν) ≤ M := by
  obtain ⟨C,hC⟩ := hC
  have hg := continuous_rayTest e hq hρ
  obtain ⟨M,hM,hm⟩ := box_test_majorant (ξ := fun _ : Y => ())
    (φ := fun _ : Unit => (C : ℂ)) hb hu continuous_const hg (compact_rayTest e hk hc)
  refine ⟨M,hM,fun L t => ?_⟩
  let z := L • e.symm (t,1)
  obtain ⟨f,hi,hf,hle⟩ := hm z
  have hdom (y : Y) : ‖φ y * (rayTest e q ρ (u y - z) : ℂ)‖ ≤ f y := by
    refine le_trans ?_ (hle y)
    have hCy : ‖φ y‖ ≤ ‖(C : ℂ)‖ := by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact (hC y).trans (le_abs_self _)
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right hCy (norm_nonneg _)
  have ht : Measurable (fun y => u y - z) :=
    (continuous_id.sub continuous_const).measurable.comp hu
  have hj : Integrable (fun y => φ y * (rayTest e q ρ (u y - z) : ℂ)) ν :=
    hi.mono' (hφ.mul (Complex.continuous_ofReal.measurable.comp
      (hg.measurable.comp ht))).aestronglyMeasurable (Eventually.of_forall hdom)
  exact ⟨hj,(integral_mono hj.norm hi hdom).trans hf⟩

theorem big_ray_bound (hb : VolumeBoxBound ν u) (hu : Measurable u)
    (hφ : Measurable φ) (hC : ∃ C : ℝ, ∀ y, ‖φ y‖ ≤ C)
    (hq : Continuous q) (hk : HasCompactSupport q) (hρ : Continuous ρ) (hc : HasCompactSupport ρ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ L t, ‖bigRayMean e ν u φ q ρ L t‖ ≤ M := by
  obtain ⟨M,hM,hm⟩ := big_ray_norm_integral e hb hu hφ hC hq hk hρ hc
  exact ⟨M,hM,fun L t => (norm_integral_le_integral_norm _).trans (hm L t).2⟩

variable (ℓ : Fin (n+1) → ℝ) (hℓ : ∀ j, 0 < ℓ j) {r : Fin (n+1) → ℝ}

omit [MeasurableSpace Y] in
theorem big_ray_zero (hr : ∀ y, r ≤ u y) (hk : HasCompactSupport q) (hc : HasCompactSupport ρ) :
    ∃ R : ℝ, ∀ L : ℝ, 1 ≤ L → ∀ t : Fin n → ℝ, R < ‖t‖ → ∀ y,
      rayTest (bigOrthantChart ℓ hℓ) q ρ
        (u y - L • (bigOrthantChart ℓ hℓ).symm (t,1)) = 0 := by
  let E := bigOrthantChart ℓ hℓ
  obtain ⟨C,hC,hb⟩ := big_orthant_bound ℓ hℓ r
  have hK : IsCompact (tsupport (rayTest E q ρ)) := compact_rayTest E hk hc
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn E.continuous.continuousOn
  refine ⟨C * (1 + |D|) + |D|,fun L hL t ht y => ?_⟩
  by_contra hne
  have hbound : ‖E (u y - L • E.symm (t,1))‖ ≤ |D| :=
    (hD _ (subset_closure hne)).trans (le_abs_self _)
  rw [map_sub,map_smul,E.apply_symm_apply,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_one,Real.norm_eq_abs] at hbound
  obtain ⟨hf,hs⟩ := max_le_iff.mp hbound
  have hh : (∑ j, ℓ j * u y j) ≤ L + |D| := by
    rw [← big_orthant_height ℓ hℓ]
    exact sub_le_iff_le_add'.mp (abs_le.mp hs).2
  have hfirst : ‖(E (u y)).1‖ ≤ C * (L + |D|) :=
    hb _ _ (hr y) (hL.trans (le_add_of_nonneg_right (abs_nonneg _))) hh
  have hp := zero_lt_one.trans_le hL
  apply (not_le.mpr ht)
  refine le_of_mul_le_mul_right ?_ hp
  calc
    ‖t‖ * L = ‖L • t‖ := by rw [norm_smul,Real.norm_of_nonneg hp.le,mul_comm]
    _ ≤ ‖(E (u y)).1‖ + ‖(E (u y)).1 - L • t‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (E (u y)).1 ((E (u y)).1 - L • t)
    _ ≤ C * (L + |D|) + |D| := add_le_add hfirst hf
    _ ≤ (C * (1 + |D|) + |D|) * L := by
      have hD' := le_mul_of_one_le_right (abs_nonneg D) hL
      linarith only [hD',mul_le_mul_of_nonneg_left hD' hC]

theorem big_ray_support (hr : ∀ y, r ≤ u y) (hk : HasCompactSupport q) (hc : HasCompactSupport ρ) :
    ∃ R : ℝ, ∀ L : ℝ, 1 ≤ L → ∀ t : Fin n → ℝ, R < ‖t‖ →
      bigRayMean (bigOrthantChart ℓ hℓ) ν u φ q ρ L t = 0 := by
  obtain ⟨R,hR⟩ := big_ray_zero ℓ hℓ hr hk hc
  exact ⟨R,fun L hL t ht => by simp [bigRayMean,hR L hL t ht]⟩

end Manin
