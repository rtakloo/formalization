import Manin.BigSlabs
import Manin.Endpoints
import Manin.PositiveMeasures
import Manin.BumpMeasure

/-! Proposition 11.1. The angular test limit is an input for compact continuous
functions of z. An exponential change of test restores the original measure.
The closed upper endpoint is included before removing the lower truncation. -/
namespace Manin

open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction

/-- Localize positive measures by a compact cutoff and use the §4 endpoint lemma. -/
theorem big_vague_interval {ν : ℝ → Measure ℝ} [∀ B, IsFiniteMeasureOnCompacts (ν B)]
    {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ z, 0 ≤ f z)
    (hv : ∀ q : ℝ → ℝ, Continuous q → HasCompactSupport q →
      Tendsto (fun B => ∫ z, q z ∂ν B) atTop (𝓝 (∫ z, f z * q z))) (u v : ℝ) :
    Tendsto (fun B => (ν B).real (Icc u v)) atTop (𝓝 (∫ z in Icc u v, f z)) := by
  obtain ⟨χ,hχ,_,hk,hpos⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_Icc (a := u) (b := v)) isClosed_empty (Set.disjoint_empty _)
  have hχn : ∀ z, 0 ≤ χ z := fun z => (hpos z).1
  have hi (B : ℝ) : Integrable χ (ν B) := χ.continuous.integrable_of_hasCompactSupport hk
  let ρ : ℝ → FiniteMeasure ℝ := fun B =>
    ⟨bumpMeasure (ν B) χ, isFiniteMeasure_withDensity_ofReal (hi B).2⟩
  let g := fun z => χ z * f z
  have hgi : Integrable g :=
    (χ.continuous.mul hf).integrable_of_hasCompactSupport (hk.mul_right (f' := f))
  have hgn : ∀ z, 0 ≤ g z := fun z => mul_nonneg (hχn z) (hn z)
  have ht : Tendsto ρ atTop (𝓝 (finiteDensity g hgi)) := by
    apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro w
    change Tendsto (fun B => ∫ z, w z ∂bumpMeasure (ν B) χ) atTop _
    simp_rw [integral_bumpMeasure χ.continuous hχn, smul_eq_mul]
    rw [integral_finiteDensity hgi hgn]
    have heq : (fun z => g z * w z) = (fun z => f z * (χ z * w z)) := by
      funext z
      unfold g
      ring
    rw [heq]
    exact hv _ (χ.continuous.mul w.continuous) (hk.mul_right (f' := w))
  have hz (z : ℝ) : (finiteDensity g hgi : Measure ℝ) {z} = 0 :=
    finiteDensity_absolutelyContinuous hgi (measure_singleton z)
  have ht' := tendsto_real_Icc_of_weak ht (hz u) (hz v)
  have he : (∫ z in Icc u v, g z) = ∫ z in Icc u v, f z := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro z hz'
    rw [show g z = χ z * f z from rfl, show χ z = 1 from hχ hz', one_mul]
  rw [finiteDensity_real_Icc hgi hgn, he] at ht'
  apply ht'.congr'
  refine Eventually.of_forall fun B => ?_
  change (bumpMeasure (ν B) χ).real (Icc u v) = (ν B).real (Icc u v)
  rw [← integral_indicator_one measurableSet_Icc, integral_bumpMeasure χ.continuous hχn,
    ← integral_indicator_one measurableSet_Icc]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  dsimp only
  by_cases hm : z ∈ Icc u v
  · rw [show χ z = 1 from hχ hm, one_smul]
  · simp [hm]

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {h : Y → ℝ}
    {a M A : ℝ} {b : ℕ}

def BigAngularTests (μ : Measure Y) (h : Y → ℝ) (a : ℝ) (b : ℕ) (A : ℝ) : Prop :=
  ∀ q : ℝ → ℝ, Continuous q → HasCompactSupport q →
    Tendsto (fun B : ℝ => (∫ y, Real.exp (-a * h y) * q (h y - Real.log B) ∂μ) /
      Real.log B ^ (b-1)) atTop (𝓝 (A * ∫ z, q z))

theorem big_angular_interval (hh : Measurable h)
    (hfin : ∀ c : ℝ, μ {y | h y ≤ c} < ⊤)
    (hA : 0 ≤ A) (hv : BigAngularTests μ h a b A) (u v : ℝ) :
    Tendsto (fun B : ℝ =>
      μ.real ((fun y => h y - Real.log B) ⁻¹' Icc u v) / bigScale a b B)
      atTop (𝓝 (∫ z in Icc u v, A * Real.exp (a*z))) := by
  let z := fun (B : ℝ) y => h y - Real.log B
  have hz (B : ℝ) : Measurable (z B) := hh.sub measurable_const
  let ν := fun B => ENNReal.ofReal (bigScale a b B)⁻¹ • μ.map (z B)
  haveI hν : ∀ B, IsFiniteMeasureOnCompacts (ν B) := by
    intro B
    haveI hm : IsFiniteMeasureOnCompacts (μ.map (z B)) := by
      constructor
      intro K hK
      obtain ⟨c,hc⟩ := hK.bddAbove
      rw [Measure.map_apply (hz B) hK.measurableSet]
      refine lt_of_le_of_lt (measure_mono ?_) (hfin (c + Real.log B))
      exact fun y hy => sub_le_iff_le_add.mp (show h y - Real.log B ≤ c from hc hy)
    exact IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top
  have hv' : ∀ q : ℝ → ℝ, Continuous q → HasCompactSupport q →
      Tendsto (fun B => ∫ s, q s ∂ν B) atTop (𝓝 (∫ s, A * Real.exp (a*s) * q s)) := by
    intro q hq hk
    let g := fun s => Real.exp (a*s) * q s
    have hg : Continuous g := (continuous_const.mul continuous_id').rexp.mul hq
    have hgc : HasCompactSupport g := hk.mul_left (f := fun s => Real.exp (a*s))
    simp_rw [mul_assoc A]
    rw [integral_const_mul]
    apply (hv g hg hgc).congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with B hB
    have hbpos := zero_lt_one.trans hB
    have he : (fun y => Real.exp (-a * h y) * g (z B y)) =
        (fun y => (B ^ a)⁻¹ * q (z B y)) := by
      funext y
      unfold g
      rw [← mul_assoc, ← Real.exp_add, Real.rpow_def_of_pos hbpos, ← Real.exp_neg]
      have hlog : -a * h y + a * z B y = -(Real.log B * a) := by unfold z; ring
      rw [hlog]
    change (∫ y, Real.exp (-a * h y) * g (z B y) ∂μ) / Real.log B ^ (b-1) =
      ∫ s, q s ∂ENNReal.ofReal (bigScale a b B)⁻¹ • μ.map (z B)
    rw [he,integral_const_mul,integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (big_scale_pos a b hB).le),
      smul_eq_mul, integral_map (hz B).aemeasurable hq.aestronglyMeasurable,
      bigScale,mul_inv,div_eq_mul_inv]
    ring
  have ht := big_vague_interval (ν := ν) (f := fun s => A * Real.exp (a*s))
    (continuous_const.mul (continuous_const.mul continuous_id').rexp)
    (fun _ => mul_nonneg hA (Real.exp_pos _).le) hv' u v
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with B hB
  unfold ν
  rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (inv_nonneg.mpr
    (big_scale_pos a b hB).le), map_measureReal_apply (hz B) measurableSet_Icc,
    div_eq_mul_inv, mul_comm]

/-- The constant A already includes the volume of the transverse slice. -/
theorem big_angular_limit (hh : Measurable h) (ha : 0 < a) (hM : 0 ≤ M)
    (hs : BigSlabBound μ h a b M) (hA : 0 ≤ A) (hv : BigAngularTests μ h a b A) :
    Tendsto (fun B : ℝ => μ.real {y | h y ≤ Real.log B} / bigScale a b B)
      atTop (𝓝 (A / a)) := by
  apply big_slab_transfer hh ha hM hs
  intro n _
  have hu : -(n : ℝ) / a ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) ha.le
  have hi := big_angular_interval hh (big_slab_finite hh ha hM hs) hA hv (-(n : ℝ) / a) 0
  rw [integral_const_mul,integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu,
    intervalIntegral.integral_comp_mul_left Real.exp ha.ne', integral_exp, mul_zero,
    Real.exp_zero, mul_div_cancel₀ _ ha.ne', smul_eq_mul] at hi
  rw [show A * (a⁻¹ * (1 - Real.exp (-(n : ℝ)))) =
    (1 - Real.exp (-(n : ℝ))) * (A / a) by ring] at hi
  exact hi

end Manin
