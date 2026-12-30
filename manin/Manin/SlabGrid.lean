import Manin.BoxTail
import Mathlib.Analysis.NormedSpace.OperatorNorm.Bilinear
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-! §4, pp. 31–32. A fixed linear chart splits off the logarithmic height.
The remaining d = b − 1 coordinates have a finite grid in a cube of
radius O(log B). The same radius in the original norm works for all
B ≥ 2 and all depths, including when d = 0. -/

namespace Manin

/-- Round each coordinate down after translating the cube into the positive
orthant. The unique point of the empty product suffices in dimension zero. -/
theorem unitGridCover (d : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ T : Finset (Fin d → ℝ), (T.card : ℝ) ≤ (2 * R + 1) ^ d ∧
      ∀ x : Fin d → ℝ, ‖x‖ ≤ R → ∃ t ∈ T, ‖x - t‖ ≤ 1 := by
  classical
  let N := ⌊2 * R⌋₊ + 1
  let grid : (Fin d → Fin N) → (Fin d → ℝ) := fun j i => ((j i).val : ℝ) - R
  refine ⟨Finset.univ.image grid, ?_, ?_⟩
  · have hc : (Finset.univ.image grid).card ≤ N ^ d := by
      simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using
        (Finset.card_image_le (s := Finset.univ) (f := grid))
    have hn : (N : ℝ) ≤ 2 * R + 1 := by
      simp only [N, Nat.cast_add, Nat.cast_one]
      exact add_le_add (Nat.floor_le (by positivity)) le_rfl
    exact (show ((Finset.univ.image grid).card : ℝ) ≤ (N : ℝ) ^ d by exact_mod_cast hc).trans
      (pow_le_pow_left₀ (by positivity) hn d)
  intro x hx
  have hb (i : Fin d) : -R ≤ x i ∧ x i ≤ R := by
    rw [← abs_le, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm x i).trans hx
  let j : Fin d → Fin N := fun i =>
    ⟨⌊x i + R⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (by linarith [(hb i).2]))⟩
  refine ⟨grid j, Finset.mem_image_of_mem grid (Finset.mem_univ _), ?_⟩
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  change ‖x i - ((⌊x i + R⌋₊ : ℝ) - R)‖ ≤ 1
  rw [Real.norm_eq_abs, abs_le]
  have hlo := Nat.floor_le (show 0 ≤ x i + R by linarith [(hb i).1])
  have hhi := Nat.lt_floor_add_one (x i + R)
  constructor <;> linarith

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Pull a unit product ball back through the chart. -/
theorem mem_chart_closedBall {d : ℕ} (e : V ≃L[ℝ] ((Fin d → ℝ) × ℝ))
    {v : V} {y : Fin d → ℝ} {z : ℝ} (hy : ‖(e v).1 - y‖ ≤ 1) (hz : |(e v).2 - z| ≤ 1) :
    v ∈ Metric.closedBall (e.symm (y, z)) ‖e.symm.toContinuousLinearMap‖ := by
  have hu : ‖e v - (y, z)‖ ≤ 1 := by
    rw [Prod.norm_def]
    exact max_le hy (Real.norm_eq_abs _ ▸ hz)
  rw [Metric.mem_closedBall, dist_eq_norm]
  have heq : v - e.symm (y, z) = e.symm (e v - (y, z)) := by
    rw [map_sub, e.symm_apply_apply]
  rw [heq]
  refine (e.symm.toContinuousLinearMap.le_opNorm _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) hu

variable {P A : Type*} [MeasurableSpace A] [MeasurableSpace V]

/-- The transverse coordinates come from the compact window control. Only
one longitudinal coordinate is needed for the strip [−k−1,−k). -/
theorem slabCover_of_chart {D : CountingData P A V}
    (e : V ≃L[ℝ] ((Fin (D.b-1) → ℝ) × ℝ))
    (he : ∀ x, (e (D.multiheight x)).2 = Real.log (D.height x)) (hw : WindowSupport D) :
    SlabCover D (fun t => Metric.closedBall t ‖e.symm.toContinuousLinearMap‖) := by
  classical
  obtain ⟨W, hW, hwin⟩ := hw
  obtain ⟨M, hM⟩ := hW.exists_bound_of_continuousOn e.continuous.fst.continuousOn
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(2 * |M| + (Real.log 2)⁻¹) ^ (D.b - 1), by positivity, ?_⟩
  intro B hB k
  have hlog := Real.log_le_log (by norm_num) hB
  have hpos := h₂.trans_le hlog
  obtain ⟨T, hcard, hT⟩ := unitGridCover (D.b-1) (mul_nonneg (abs_nonneg M) hpos.le)
  let z := Real.log B - (k : ℝ)
  let center := fun y : Fin (D.b-1) → ℝ => e.symm (y, z)
  refine ⟨T.image center, ?_, ?_⟩
  · have h1 : 1 ≤ (Real.log 2)⁻¹ * Real.log B := by
      rw [← div_eq_inv_mul, one_le_div h₂]
      exact hlog
    rw [← mul_pow]
    refine (Nat.cast_le.mpr (Finset.card_image_le (s := T) (f := center))).trans
      (hcard.trans (pow_le_pow_left₀ (by positivity) ?_ _))
    rw [add_mul, mul_assoc]
    exact add_le_add le_rfl h1
  intro x hx hz
  have hxW := hM _ (hwin B hB x hx)
  have htrans : ‖(e (D.multiheight x)).1‖ ≤ |M| * Real.log B := by
    let u := (Real.log B)⁻¹ • D.multiheight x
    have hu : Real.log B • u = D.multiheight x := smul_inv_smul₀ hpos.ne' _
    rw [← hu, map_smul, Prod.smul_fst, mul_comm]
    refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_left (hxW.trans (le_abs_self M)) hpos.le
  obtain ⟨y, hy, hclose⟩ := hT _ htrans
  refine ⟨center y, Finset.mem_image_of_mem center hy, mem_chart_closedBall e hclose ?_⟩
  rw [he, abs_le]
  rw [Set.mem_Ico, Nat.cast_add, Nat.cast_one] at hz
  unfold z
  constructor <;> linarith [hz.1, hz.2]

end Manin
