import Manin.Motion
import Manin.BallPoints

/-! §4, pp. 27–28. The transported sums are locally finite, and
evaluating at the identity recovers the weights of (4.1). -/

namespace Manin

open Filter Set Topology MeasureTheory

variable {K P A V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {h : K → P → V} {orbit : K → P → A}

/-- A single summand before averaging over the translating group. -/
noncomputable def transportedWeight (κ : V →L[ℝ] ℝ) (h : K → P → V)
    (orbit : K → P → A) (φ : A → ℂ) (g : V → ℝ) (t : V) (k : K) (x : P) : ℂ :=
  (Real.exp (-κ (h k x)) : ℂ) * φ (orbit k x) * (g (h k x - t) : ℂ)

noncomputable def transportedSum (κ : V →L[ℝ] ℝ) (h : K → P → V)
    (orbit : K → P → A) (φ : A → ℂ) (g : V → ℝ) (t : V) (k : K) : ℂ :=
  ∑' x, transportedWeight κ h orbit φ g t k x

variable [MeasurableSpace A] [MeasurableSpace V] {D : CountingData P A V}
    {κ : V →L[ℝ] ℝ}

/-- Factor off the unshifted inverse height. The residual factor keeps
the change in anticanonical metric with the negative exponential sign. -/
theorem transportedWeight_factor (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x))
    (h : K → P → V) (orbit : K → P → A) (φ : A → ℂ) (g : V → ℝ) (t : V) (k : K) (x : P) :
    transportedWeight κ h orbit φ g t k x =
      ((Real.exp (-κ (h k x - D.multiheight x)) : ℂ) * φ (orbit k x) *
        (g (D.multiheight x - t + (h k x - D.multiheight x)) : ℂ)) *
      ((D.height x)⁻¹ : ℝ) := by
  rw [transportedWeight, map_sub, hh, neg_sub, Real.exp_sub,
    Real.exp_log (D.height_pos x), Real.exp_neg,
    show D.multiheight x - t + (h k x - D.multiheight x) = h k x - t by abel]
  have hn : (D.height x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (D.height_pos x).ne'
  rw [Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_inv]
  field_simp
  ring

theorem transportedWeight_one [Monoid K] (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x))
    (h1 : ∀ x, h 1 x = D.multiheight x) (ho1 : ∀ x, orbit 1 x = D.adelic x)
    (φ : A → ℂ) (g : V → ℝ) (t : V) (x : P) :
    transportedWeight κ h orbit φ g t 1 x = translatedWeight D φ g t x := by
  rw [transportedWeight_factor hh]
  simp [translatedWeight, h1, ho1, div_eq_mul_inv, mul_assoc]

variable [TopologicalSpace K] [Monoid K] [TopologicalSpace A]

omit [MeasurableSpace V] [MeasurableSpace A] in
/-- The displacement formula on a compact neighborhood gives continuity
in the group variable, without right or left invariance of the metrics. -/
theorem continuous_transport_of_ratios [LocallyCompactSpace K]
    (hr : LocalMetricRatios h orbit) (x : P) : Continuous (fun k => h k x) := by
  rw [continuous_iff_continuousAt]
  intro k
  obtain ⟨L, hL, hk⟩ := exists_compact_mem_nhds k
  obtain ⟨F, hf, _, he⟩ := displacement_of_ratios hr hL
  have hc : Continuous (fun u => F (u, orbit 1 x) + h 1 x) :=
    (hf.comp (continuous_id.prodMk continuous_const)).add continuous_const
  apply (hc.continuousAt (x := k)).congr_of_eventuallyEq
  filter_upwards [hk] with u hu
  have hu' := he u hu 1 x
  rw [one_mul] at hu'
  simp [← hu']

variable [CompactSpace A]

/-- One finite index set suffices for every group element in L at a given
translate t. Its construction only uses variation and the height windows. -/
theorem exists_transport_window (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x))
    (hr : LocalMetricRatios h orbit) (h1 : ∀ x, h 1 x = D.multiheight x)
    {L : Set K} (hL : IsCompact L) (φ : A → ℂ) {g : V → ℝ} (hc : HasCompactSupport g) (t : V) :
    ∃ s : Finset P, ∀ k ∈ L, ∀ x ∉ s, transportedWeight κ h orbit φ g t k x = 0 := by
  obtain ⟨R, hR⟩ := bounded_variation_of_ratios hr hL
  obtain ⟨r, hr'⟩ := (show IsCompact (tsupport g) from hc).exists_bound_of_continuousOn
    continuous_id.continuousOn
  obtain ⟨s, hs⟩ := exists_ball_points hh t (R + r)
  refine ⟨s, fun k hk x hx => ?_⟩
  have hz : g (h k x - t) = 0 := by
    by_contra hn
    apply hx
    rw [hs]
    have hd := hR k hk 1 x
    rw [one_mul, h1, norm_sub_rev] at hd
    exact (norm_sub_le_norm_sub_add_norm_sub _ (h k x) _).trans
      (add_le_add hd (hr' _ (subset_closure hn)))
  simp [transportedWeight, hz]

/-- The total sum always represents a finite sum under the ratio data. -/
theorem hasSum_transportedWeight (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x))
    (hr : LocalMetricRatios h orbit) (h1 : ∀ x, h 1 x = D.multiheight x)
    (φ : A → ℂ) {g : V → ℝ} (hc : HasCompactSupport g) (t : V) (k : K) :
    HasSum (transportedWeight κ h orbit φ g t k) (transportedSum κ h orbit φ g t k) := by
  obtain ⟨s, hs⟩ := exists_transport_window hh hr h1 (isCompact_singleton (x := k)) φ hc t
  exact (hasSum_sum_of_ne_finset_zero (hs k (mem_singleton k))).summable.hasSum

end Manin
