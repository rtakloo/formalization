import Manin.BigVolume

/-! Proposition 11.1. A bounded nonnegative test can be absorbed into
the ambient measure. It need not have compact support on the group. -/
namespace Manin
open MeasureTheory Filter Topology Set

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {φ h H : Y → ℝ}
    {a M A C : ℝ} {b : ℕ}

theorem big_test_slabs (hh : Measurable h) (hs : BigSlabBound μ h a b M)
    (hf : Measurable φ) (hn : ∀ y, 0 ≤ φ y) (hc : 0 ≤ C) (hb : ∀ y, φ y ≤ C) :
    BigSlabBound (bumpMeasure μ φ) h a b (C * M) := by
  filter_upwards [hs] with B hB u hu
  let S := (fun y => h y - Real.log B) ⁻¹' Icc (u-1) u
  have hS : MeasurableSet S := (hh.sub measurable_const) measurableSet_Icc
  let g := fun y => Real.exp (-a * h y)
  have hi : Integrable g (μ.restrict S) := (hB u hu).1
  have hw : Integrable (fun y => φ y * g y) (μ.restrict S) :=
    hi.bdd_mul hf.aestronglyMeasurable ⟨C,fun y => by
      rw [Real.norm_of_nonneg (hn y)]
      exact hb y⟩
  have ht : ∀ᵐ y ∂μ.restrict S, ENNReal.ofReal (φ y) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  constructor
  · change Integrable g ((bumpMeasure μ φ).restrict S)
    rw [bumpMeasure, restrict_withDensity hS,
      integrable_withDensity_iff_integrable_smul' hf.ennreal_ofReal ht]
    simpa only [ENNReal.toReal_ofReal (hn _),smul_eq_mul] using hw
  · change (∫ y, g y ∂(bumpMeasure μ φ).restrict S) ≤ C * M * Real.log B ^ (b-1)
    rw [bumpMeasure, restrict_withDensity hS,
      integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal ht]
    simp_rw [ENNReal.toReal_ofReal (hn _),smul_eq_mul]
    calc
      _ ≤ ∫ y in S, C * g y ∂μ := integral_mono hw (hi.const_mul C)
        (fun y => mul_le_mul_of_nonneg_right (hb y) (Real.exp_pos _).le)
      _ = C * ∫ y in S, g y ∂μ := integral_const_mul _ _
      _ ≤ C * (M * Real.log B ^ (b-1)) := mul_le_mul_of_nonneg_left (hB u hu).2 hc
      _ = _ := (mul_assoc ..).symm

theorem big_test_mass (μ : Measure Y) (hf : Measurable φ) (hn : ∀ y, 0 ≤ φ y)
    {S : Set Y} (hS : MeasurableSet S) :
    (bumpMeasure μ φ).real S = ∫ y in S, φ y ∂μ := by
  rw [measureReal_def,bumpMeasure,withDensity_apply _ hS]
  exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn)
    hf.aestronglyMeasurable).symm

/-- Weighted angular input, with the test and height on the original space. -/
def BigTestAngular (μ : Measure Y) (H φ : Y → ℝ) (a : ℝ) (b : ℕ) (A : ℝ) : Prop :=
  ∀ q : ℝ → ℝ, Continuous q → HasCompactSupport q →
    Tendsto (fun B : ℝ => (∫ y, φ y * H y ^ (-a) * q (Real.log (H y) - Real.log B) ∂μ) /
      Real.log B ^ (b-1)) atTop (𝓝 (A * ∫ z, q z))

theorem big_test_angular (hH : ∀ y, 0 < H y) (hf : Measurable φ) (hn : ∀ y, 0 ≤ φ y)
    (hv : BigTestAngular μ H φ a b A) :
    BigAngularTests (bumpMeasure μ φ) (fun y => Real.log (H y)) a b A := by
  intro q hq hk
  apply (hv q hq hk).congr'
  refine Eventually.of_forall fun B => ?_
  change (∫ y, φ y * H y ^ (-a) * q (Real.log (H y) - Real.log B) ∂μ) /
      Real.log B ^ (b-1) =
    (∫ y, Real.exp (-a * Real.log (H y)) * q (Real.log (H y) - Real.log B)
      ∂bumpMeasure μ φ) / Real.log B ^ (b-1)
  rw [bumpMeasure,integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply congrArg (fun r : ℝ => r / Real.log B ^ (b-1))
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only
  rw [ENNReal.toReal_ofReal (hn y),smul_eq_mul,Real.rpow_def_of_pos (hH y),
    mul_comm (Real.log (H y)) (-a),mul_assoc]

theorem big_test_height_limit (hH : ∀ y, 0 < H y) (hm : Measurable H) (ha : 0 < a)
    (hM : 0 ≤ M) (hs : BigSlabBound μ (fun y => Real.log (H y)) a b M)
    (hf : Measurable φ) (hn : ∀ y, 0 ≤ φ y) (hc : 0 ≤ C) (hb : ∀ y, φ y ≤ C)
    (hA : 0 ≤ A) (hv : BigTestAngular μ H φ a b A) :
    Tendsto (fun B : ℝ => (∫ y in {y | H y ≤ B}, φ y ∂μ) / bigScale a b B)
      atTop (𝓝 (A / a)) := by
  have hw := big_test_slabs hm.log hs hf hn hc hb
  have ht := big_height_limit hH hm ha (mul_nonneg hc hM) hw hA (big_test_angular hH hf hn hv)
  refine ht.congr' (Eventually.of_forall fun B => ?_)
  exact congrArg (fun r : ℝ => r / bigScale a b B)
    (big_test_mass μ hf hn (measurableSet_le hm measurable_const))

end Manin
