import Manin.UnitaryAbel

namespace Manin
open Filter Real Topology
open scoped Classical NumberField

noncomputable def unitaryMass (W : Finset ℕ) : ℝ :=
  ∑ p ∈ W, (p : ℝ)⁻¹

theorem unitary_window_mass {P : Set ℕ} {δ : ℝ} (h : UnitaryPrimeEstimate P δ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ U : ℝ in atTop, ∀ V : ℝ, U < V →
      |unitaryMass (unitaryWindow P U V) - δ * log (log V / log U)| < ε := by
  obtain ⟨C,hc⟩ := unitary_reciprocal_limit h
  obtain ⟨A,hA⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp hc) (ε / 2) (half_pos he))
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_ge_atTop A] with U hU hu
  intro V hv
  have h1 := hA U hu
  have h2 := hA V (hu.trans hv.le)
  rw [Real.dist_eq] at h1 h2
  rw [unitaryMass, unitaryWindow, Finset.sum_sdiff_eq_sub (unitary_below_mono P hv.le),
    log_div (log_pos (hU.trans hv)).ne' (log_pos hU).ne']
  rw [abs_lt] at h1 h2 ⊢
  constructor <;> linarith

theorem unitary_split_window_mass (ht : UnitaryChebotarev)
    (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (F : Finset ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ U : ℝ in atTop, ∀ V : ℝ, U < V →
      |unitaryMass (unitaryWindow (unitarySplit E \ (F : Set ℕ)) U V) -
        (Module.finrank ℚ E : ℝ)⁻¹ * log (log V / log U)| < ε :=
  unitary_window_mass (unitary_exclude_estimate (unitary_split_estimate ht E) F) he

end Manin
