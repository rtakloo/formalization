import Manin.UnitaryReciprocal
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! §33. Keep all complete dyadic blocks of a prime window. Removing
the two partial blocks changes the reciprocal mass by a uniform o(1). -/

namespace Manin

open Filter Topology Real
open scoped Classical

noncomputable def unitaryDyadic (P : Set ℕ) (U V : ℝ) : Finset ℕ :=
  ((Finset.range ⌊logb 2 V⌋₊).filter
    (fun i => U ≤ (2 : ℝ)^i ∧ (2 : ℝ)^(i+1) ≤ V)).biUnion
      (fun i => unitaryWindow P ((2 : ℝ)^i) ((2 : ℝ)^(i+1)))

theorem unitary_mem_dyadic {P : Set ℕ} {U V : ℝ} {p : ℕ} (hv : 0 < V) :
    p ∈ unitaryDyadic P U V ↔ ∃ i : ℕ, U ≤ (2 : ℝ)^i ∧ (2 : ℝ)^(i+1) ≤ V ∧
      p ∈ unitaryWindow P ((2 : ℝ)^i) ((2 : ℝ)^(i+1)) := by
  simp only [unitaryDyadic, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨i, ⟨_, hu, hi⟩, hp⟩
    exact ⟨i, hu, hi, hp⟩
  · rintro ⟨i, hu, hi, hp⟩
    refine ⟨i, ⟨?_, hu, hi⟩, hp⟩
    change i + 1 ≤ ⌊logb 2 V⌋₊
    apply Nat.le_floor
    rw [le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hv, rpow_natCast]
    exact hi

theorem unitary_dyadic_subset (P : Set ℕ) {U V : ℝ} (hu : 2 ≤ U) (hv : U ≤ V) :
    unitaryDyadic P U V ⊆ unitaryWindow P U V := by
  intro p hp
  obtain ⟨i, h₁, h₂, h⟩ := (unitary_mem_dyadic (by linarith : 0 < V)).mp hp
  obtain ⟨hn, hP, hlo, hhi⟩ := unitary_mem_window.mp h
  exact unitary_mem_window.mpr ⟨hn, hP, h₁.trans hlo, hhi.trans_le h₂⟩

theorem unitary_dyadic_inner (P : Set ℕ) {U V : ℝ} (hu : 2 ≤ U) (hv : U ≤ V) :
    unitaryWindow P (2*U) (V/2) ⊆ unitaryDyadic P U V := by
  intro p hp
  obtain ⟨hn, hP, hlo, hhi⟩ := unitary_mem_window.mp hp
  obtain ⟨i, hi, hi'⟩ := exists_nat_pow_near (by linarith : 1 ≤ (p : ℝ))
    (by norm_num : (1 : ℝ) < 2)
  apply (unitary_mem_dyadic (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (hu.trans hv))).mpr
  refine ⟨i, ?_, ?_, unitary_mem_window.mpr ⟨hn, hP, hi, hi'⟩⟩
  · rw [pow_succ] at hi'
    linarith
  · rw [pow_succ]
    linarith

private theorem dyadic_log_limit (δ : ℝ) :
    Tendsto (fun x : ℝ => δ * log (log (2 * x) / log x)) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => log 2 / log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have hl := ((ht.add_const 1).log (by norm_num)).const_mul δ
  rw [zero_add, log_one, mul_zero] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) (zero_lt_one.trans hx).ne',
    add_div, div_self (log_pos hx).ne']

private theorem dyadic_mass_mono {A B : Finset ℕ} (h : A ⊆ B) :
    unitaryMass A ≤ unitaryMass B :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)

theorem unitary_dyadic_mass {P : Set ℕ} {δ : ℝ} (h : UnitaryPrimeEstimate P δ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ U : ℝ in atTop, ∀ V : ℝ, 4 * U < V →
      |unitaryMass (unitaryDyadic P U V) - δ * log (log V / log U)| < ε := by
  have he' : 0 < ε / 3 := by positivity
  obtain ⟨A, hA⟩ := eventually_atTop.mp (unitary_window_mass h he')
  obtain ⟨B, hB⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp (dyadic_log_limit δ)) _ he')
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop A, eventually_ge_atTop B]
    with U hu hU hU'
  intro V hv
  have huv : U ≤ V := by linarith
  have hupper := dyadic_mass_mono (unitary_dyadic_subset P hu huv)
  have hlower := dyadic_mass_mono (unitary_dyadic_inner P hu huv)
  have h₁ := hA U hU V (by linarith)
  have h₂ := hA (2*U) (by linarith) (V/2) (by linarith)
  have h₃ := hB U hU'
  have h₄ := hB (V/2) (by linarith)
  rw [Real.dist_eq, sub_zero] at h₃
  rw [Real.dist_eq, sub_zero, mul_div_cancel₀ V (by norm_num : (2 : ℝ) ≠ 0)] at h₄
  have h0 := (log_pos (by linarith : 1 < U)).ne'
  have h1 := (log_pos (by linarith : 1 < V)).ne'
  have h2 := (log_pos (by linarith : 1 < 2*U)).ne'
  have h3 := (log_pos (by linarith : 1 < V/2)).ne'
  rw [log_div h3 h2, abs_lt] at h₂
  rw [log_div h2 h0, abs_lt] at h₃
  rw [log_div h1 h3, abs_lt] at h₄
  rw [log_div h1 h0, abs_lt] at h₁ ⊢
  constructor <;> linarith

end Manin
