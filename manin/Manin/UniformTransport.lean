import Manin.Transport
import Manin.ShiftedTest
import Manin.SmallAverages

/-! Uniform control in the center and integrability of the transported
sum for the removal of the smoothing measure, §4, pp. 28–30. -/

namespace Manin

open Filter Set Topology MeasureTheory

variable {K P A V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace A] [MeasurableSpace V] {D : CountingData P A V}
    [TopologicalSpace K] [Monoid K] [LocallyCompactSpace K]
    [TopologicalSpace A] [CompactSpace A]
    {κ : V →L[ℝ] ℝ} {h : K → P → V} {orbit : K → P → A}
    {act : K × A → A} {φ : A → ℂ} {g : V → ℝ}

/-- One radius works for every tolerance. The constant from (4.6) for
this radius controls the sum of the individual approximation errors. -/
theorem uniform_transport [ProperSpace V]
    (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x))
    (hb : ∀ r : ℝ, BoxMass D (fun t => Metric.closedBall t r))
    (ha : Continuous act) (ha1 : ∀ y, act (1,y) = y)
    (hr : LocalMetricRatios h orbit) (h1 : ∀ x, h 1 x = D.multiheight x)
    (ho1 : ∀ x, orbit 1 x = D.adelic x) (ho : ∀ k x, orbit k x = act (k,D.adelic x))
    (hφ : Continuous φ) (hg : Continuous g) (hc : HasCompactSupport g) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in 𝓝 (1 : K), ∀ t,
      ‖transportedSum κ h orbit φ g t k - transportedSum κ h orbit φ g t 1‖ ≤ ε := by
  obtain ⟨r, hu⟩ := eventually_shifted_test κ ha ha1 hr h1 ho1 ho hφ hg hc
  obtain ⟨M, hM, hm⟩ := hb r
  intro ε hε
  have hp : 0 < M + 1 := by linarith
  have hd := div_pos hε hp
  filter_upwards [hu _ hd] with k hk t
  have hδ : ε / (M + 1) * M ≤ ε :=
    (mul_le_mul_of_nonneg_left (by linarith : M ≤ M + 1) hd.le).trans_eq
      (div_mul_cancel₀ _ hp.ne')
  unfold transportedSum
  refine (norm_tsum_sub_le_of_ball hh hm t hd.le ?_ ?_).trans hδ
  · intro x hx
    obtain ⟨hz, hz'⟩ := (hk x (D.multiheight x - t)).2 hx
    rw [transportedWeight_factor hh, transportedWeight_one hh h1 ho1, hz']
    simp [translatedWeight, hz]
  intro x
  rw [transportedWeight_factor hh, transportedWeight_factor hh h (k := 1)]
  simp only [h1, ho1, sub_self, map_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul,
    add_zero, ← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (D.height_pos x))]
  exact mul_le_mul_of_nonneg_right (hk x (D.multiheight x - t)).1.le
    (inv_nonneg.mpr (D.height_pos x).le)

/-- The probability bump may be supported on any compact set. -/
theorem integrable_transportedSum [MeasurableSpace K] [OpensMeasurableSpace K]
    (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x))
    (ha : Continuous act) (hr : LocalMetricRatios h orbit) (h1 : ∀ x, h 1 x = D.multiheight x)
    (ho : ∀ k x, orbit k x = act (k,D.adelic x))
    (hφ : Continuous φ) (hg : Continuous g) (hc : HasCompactSupport g)
    {μ : Measure K} [IsProbabilityMeasure μ] {L : Set K} (hL : IsCompact L)
    (hs : ∀ᵐ k ∂μ, k ∈ L) (t : V) :
    Integrable (transportedSum κ h orbit φ g t) μ := by
  obtain ⟨s, hz⟩ := exists_transport_window hh hr h1 hL φ hc t
  refine integrable_tsum_of_compact_window hL hs ?_ hz
  intro x
  have hcont := continuous_transport_of_ratios hr x
  have ho' : Continuous (fun k => orbit k x) := by
    simp only [ho]
    exact ha.comp (continuous_id.prodMk continuous_const)
  exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (κ.continuous.comp hcont).neg)).mul
    (hφ.comp ho')).mul (Complex.continuous_ofReal.comp (hg.comp (hcont.sub continuous_const)))

end Manin
