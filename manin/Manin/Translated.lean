import Manin.BoxTail
import Manin.ConeControl
import Manin.Products

/-! §4, pp. 27–31. Translates along one ray in (4.1), a uniform bound
for absolute weights and the vanishing outside the dual cone. -/

namespace Manin

open MeasureTheory Filter Set Topology

variable {P A V : Type*} [MeasurableSpace A] [MeasurableSpace V]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A summand in (4.1), with real-valued test on the height space. -/
noncomputable def translatedWeight (D : CountingData P A V) (φ : A → ℂ)
    (g : V → ℝ) (t : V) (x : P) : ℂ :=
  φ (D.adelic x) * ((g (D.multiheight x - t) / D.height x : ℝ) : ℂ)

variable [TopologicalSpace A]

/-- The fixed-direction part of (4.1). Only this consequence is needed
for the passage to (4.8). The measure dt is the lattice measure. -/
def TranslatedAt (D : CountingData P A V) (dt : Measure V) (u : V) : Prop :=
  ∀ (φ : A → ℂ) (g : V → ℝ), Continuous φ → Continuous g → HasCompactSupport g →
    Tendsto (fun B : ℝ => ∑' x, translatedWeight D φ g (Real.log B • u) x) atTop
      (𝓝 ((D.beta : ℂ) * (∫ a, φ a ∂D.omega) * ((∫ w, g w ∂dt : ℝ) : ℂ)))

omit [NormedSpace ℝ V] in
/-- Bound all finite sums of absolute values, uniformly in the center t. -/
theorem translatedWeight_bound [CompactSpace A] {D : CountingData P A V}
    (hb : ∀ r : ℝ, BoxMass D (fun t => Metric.closedBall t r))
    {φ : A → ℂ} {g : V → ℝ} (hφ : Continuous φ) (hg : Continuous g) (hc : HasCompactSupport g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : V) (s : Finset P), ∑ x ∈ s, ‖translatedWeight D φ g t x‖ ≤ M := by
  classical
  have hK : IsCompact (tsupport g) := hc
  obtain ⟨r, hr⟩ := hK.exists_bound_of_continuousOn (continuous_id.continuousOn)
  obtain ⟨U, hU⟩ := (isCompact_univ.prod hK).exists_bound_of_continuousOn
    ((hφ.comp continuous_fst).mul (Complex.continuous_ofReal.comp (hg.comp continuous_snd))).continuousOn
  obtain ⟨K, hK0, hmass⟩ := hb r
  refine ⟨|U| * K, mul_nonneg (abs_nonneg _) hK0, fun t s => ?_⟩
  let S := s.filter fun x => D.multiheight x - t ∈ tsupport g
  have hS : ∀ x ∈ S, D.multiheight x ∈ Metric.closedBall t r := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hr _ (Finset.mem_filter.mp hx).2
  calc
    _ = ∑ x ∈ S, ‖translatedWeight D φ g t x‖ := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hn => ?_
      have he : g (D.multiheight x - t) = 0 := by
        by_contra hz
        exact hn (Finset.mem_filter.mpr ⟨hx, subset_closure hz⟩)
      simp [translatedWeight, he]
    _ ≤ ∑ x ∈ S, |U| * (D.height x)⁻¹ := by
      refine Finset.sum_le_sum fun x hx => ?_
      have H : ‖φ (D.adelic x) * (g (D.multiheight x - t) : ℂ)‖ ≤ U :=
        hU (D.adelic x, D.multiheight x - t) ⟨mem_univ _, (Finset.mem_filter.mp hx).2⟩
      rw [translatedWeight, div_eq_mul_inv, Complex.ofReal_mul, ← mul_assoc, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (D.height_pos x))]
      exact mul_le_mul_of_nonneg_right (H.trans (le_abs_self U)) (inv_nonneg.mpr (D.height_pos x).le)
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hmass t S hS) (abs_nonneg _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace (E →L[ℝ] ℝ)]

omit [TopologicalSpace A] in
/-- A negative pairing with just one member of the cone excludes all
points of a fixed translated compact set, eventually along this ray. -/
theorem eventually_zero_translatedWeight {D : CountingData P A (E →L[ℝ] ℝ)} {C : Set E}
    (hs : TranslatedConeSupport D C) {u : E →L[ℝ] ℝ} (hu : ¬ ∀ y ∈ C, 0 ≤ u y)
    (φ : A → ℂ) {g : (E →L[ℝ] ℝ) → ℝ} (hc : HasCompactSupport g) :
    ∀ᶠ B : ℝ in atTop, ∀ x, translatedWeight D φ g (Real.log B • u) x = 0 := by
  push_neg at hu
  obtain ⟨y, hy, hneg⟩ := hu
  obtain ⟨t₀, ht⟩ := hs
  obtain ⟨R, hR⟩ := (show IsCompact (tsupport g) from hc).exists_bound_of_continuousOn
    (ContinuousLinearMap.apply ℝ ℝ y).continuous.continuousOn
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_gt_atTop ((R - t₀ y) / -u y))]
    with B hB x
  have hzero : g (D.multiheight x - Real.log B • u) = 0 := by
    by_contra hz
    have hm : D.multiheight x - Real.log B • u ∈ tsupport g := subset_closure hz
    have hh : ‖(D.multiheight x - Real.log B • u) y‖ ≤ R := hR _ hm
    rw [Real.norm_eq_abs, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul] at hh
    have hl := ht x y hy
    rw [ContinuousLinearMap.sub_apply] at hl
    have ht' := (div_lt_iff₀ (neg_pos.mpr hneg)).mp hB
    linarith [(abs_le.mp hh).2]
  simp [translatedWeight, hzero]

end Manin
