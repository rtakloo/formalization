import QuadraticTwists.Moments
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Localizing weighted estimates to continuity sets

The event and its ambient population may vary with the index. Continuous
test estimates are needed only for each fixed test, with no uniformity in
the approximation to a characteristic function. -/

noncomputable section
namespace QuadraticTwists.Arithmetic.Transfer
open Filter Finset MeasureTheory
open scoped Topology Classical

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Minorants obtained from the distance to the complement. The case of an
empty complement is treated separately since its real infimum distance is zero. -/
theorem continuous_minorants (μ : Measure X) [IsFiniteMeasure μ] (g : X → ℝ)
    (hg : Continuous g) (hg' : ∀ z, 0 ≤ g z) (B : Set X) (hb : MeasurableSet B)
    (hfr : μ (frontier B) = 0) :
    ∃ G : ℕ → X → ℝ, (∀ n, Continuous (G n)) ∧
      (∀ n z, 0 ≤ G n z) ∧ (∀ n z, G n z ≤ if z ∈ B then 1 else 0) ∧
      Tendsto (fun n => ∫ z, G n z * g z ∂μ) atTop (𝓝 (∫ z in B, g z ∂μ)) := by
  by_cases he : B = Set.univ
  · subst B
    refine ⟨fun _ _ => 1, fun _ => continuous_const, fun _ _ => zero_le_one,
      by simp, ?_⟩
    simp
  have hne : Bᶜ.Nonempty := Set.nonempty_compl.mpr he
  let G (n : ℕ) (z : X) := min ((n : ℝ) * Metric.infDist z Bᶜ) 1
  have hG (n : ℕ) : Continuous (G n) :=
    (continuous_const.mul (Metric.continuous_infDist_pt Bᶜ)).min continuous_const
  have hpos (n : ℕ) (z : X) : 0 ≤ G n z :=
    le_min (mul_nonneg (Nat.cast_nonneg n) Metric.infDist_nonneg) zero_le_one
  have hzero (n : ℕ) (z : X) (hz : z ∉ B) : G n z = 0 := by
    simp [G, Metric.infDist_zero_of_mem (show z ∈ Bᶜ from hz)]
  refine ⟨G, hG, hpos, ?_, ?_⟩
  · intro n z
    split
    · exact min_le_right _ _
    · exact (hzero n z (by assumption)).le
  rw [← integral_indicator hb]
  refine tendsto_integral_of_dominated_convergence g (fun n => (hG n |>.mul hg).aestronglyMeasurable)
    (hg.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact) ?_ ?_
  · intro n
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hpos n z) (hg' z))]
    exact mul_le_of_le_one_left (hg' z) (min_le_right _ _)
  have hao : ∀ᵐ z ∂μ, z ∉ frontier B := by simpa [ae_iff] using hfr
  filter_upwards [hao] with z hz
  apply tendsto_const_nhds.congr'
  by_cases hzB : z ∈ B
  · rw [frontier_eq_closure_inter_closure] at hz
    have hd : 0 < Metric.infDist z Bᶜ :=
      (Metric.infDist_pos_iff_not_mem_closure hne).mp
        (fun h => hz ⟨subset_closure hzB, h⟩)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (1 / Metric.infDist z Bᶜ))] with n hn
    simp [G, min_eq_right ((div_le_iff₀ hd).mp hn), Set.indicator_of_mem hzB]
  · exact Eventually.of_forall fun n => by simp [hzero n z hzB, hzB]

variable (μ : Measure X) [IsFiniteMeasure μ] (g : X → ℝ)
    (hg : Continuous g) {d : ℕ → ℕ} (x : ∀ k, Fin (d k) → X)
    (w : ∀ k, Fin (d k) → ℝ) (hw : ∀ k i, 0 ≤ w k i)

include hg hw in
/-- A lower estimate for each continuous nonnegative test gives the same
lower estimate on any continuity set. No total-mass limit is needed here. -/
theorem lower_on_continuity_set (hg' : ∀ z, 0 ≤ g z)
    (s : ∀ k, Finset (Fin (d k))) {ρ : ℝ}
    (hl : ∀ G : X → ℝ, Continuous G → (∀ z, 0 ≤ G z) →
      Moments.Lower (fun k => ∑ i ∈ s k, w k i * G (x k i)) (ρ * (∫ z, G z * g z ∂μ)))
    (B : Set X) (hb : MeasurableSet B) (hfr : μ (frontier B) = 0) :
    Moments.Lower (fun k => ∑ i ∈ (s k).filter (fun i => x k i ∈ B), w k i)
      (ρ * (∫ z in B, g z ∂μ)) := by
  obtain ⟨G, hG, hpos, hle, ht⟩ := continuous_minorants μ g hg hg' B hb hfr
  apply Moments.lower_of_limit (ht.const_mul ρ)
  refine Eventually.of_forall fun n p hp => ?_
  filter_upwards [hl (G n) (hG n) (hpos n) p hp] with k hk
  apply lt_of_lt_of_le hk
  rw [sum_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa [mul_ite] using mul_le_mul_of_nonneg_left (hle n (x k i)) (hw k i)

include hg hw in
/-- Convergence for the full population follows by applying the lower
estimate to both the given set and its complement. -/
theorem tendsto_on_continuity_set (hg' : ∀ z, 0 ≤ g z)
    (hc : ∀ G : X → ℝ, Continuous G →
      Tendsto (fun k => ∑ i, w k i * G (x k i)) atTop (𝓝 (∫ z, G z * g z ∂μ)))
    (B : Set X) (hb : MeasurableSet B) (hfr : μ (frontier B) = 0) :
    Tendsto (fun k => ∑ i ∈ univ.filter (fun i => x k i ∈ B), w k i)
      atTop (𝓝 (∫ z in B, g z ∂μ)) := by
  have hl (A : Set X) (ha : MeasurableSet A) (hf : μ (frontier A) = 0) :
      Moments.Lower (fun k => ∑ i ∈ univ.filter (fun i => x k i ∈ A), w k i)
        (∫ z in A, g z ∂μ) := by
    have h := lower_on_continuity_set μ g hg x w hw hg' (fun _ => univ) (ρ := 1)
      (fun G hG _ p hp => (hc G hG).eventually_const_lt (by simpa using hp)) A ha hf
    simpa using h
  refine tendsto_order.2 ⟨hl B hb hfr, ?_⟩
  intro p hp
  have hgint : Integrable g μ := hg.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hsplit := integral_add_compl hb hgint
  have ht : Tendsto (fun k => ∑ i, w k i) atTop (𝓝 (∫ z, g z ∂μ)) := by
    simpa using hc (fun _ => 1) continuous_const
  obtain ⟨q, hq, hq'⟩ := exists_between (show (∫ z, g z ∂μ) - p < ∫ z in Bᶜ, g z ∂μ by linarith)
  filter_upwards [hl Bᶜ hb.compl (by simpa using hfr) q hq',
    ht.eventually_lt_const (show (∫ z, g z ∂μ) < p + q by linarith)] with k h1 h2
  have hs := sum_filter_add_sum_filter_not univ (fun i => x k i ∈ B) (w k)
  simp only [Set.mem_compl_iff] at h1
  linarith

/-- Continuous tests imply a localized mass bound and a relative frequency
bound. Positivity of the interior measure guarantees a positive limiting
denominator by strict positivity of the density. -/
theorem continuity_set (μ : Measure X) [IsFiniteMeasure μ] (g : X → ℝ)
    (hg : Continuous g) (hg' : ∀ z, 0 < g z) {d : ℕ → ℕ}
    (x : ∀ k, Fin (d k) → X) (w : ∀ k, Fin (d k) → ℝ) (hw : ∀ k i, 0 ≤ w k i)
    (s : ∀ k, Finset (Fin (d k))) {ρ : ℝ} (_hr : 0 ≤ ρ)
    (hc : ∀ G : X → ℝ, Continuous G →
      Tendsto (fun k => ∑ i, w k i * G (x k i)) atTop (𝓝 (∫ z, G z * g z ∂μ)))
    (hl : ∀ G : X → ℝ, Continuous G → (∀ z, 0 ≤ G z) →
      Moments.Lower (fun k => ∑ i ∈ s k, w k i * G (x k i)) (ρ * (∫ z, G z * g z ∂μ)))
    (B : Set X) (hb : MeasurableSet B) (hfr : μ (frontier B) = 0) :
    let m := ∫ z in B, g z ∂μ
    let F := fun k => ∑ i ∈ univ.filter (fun i => x k i ∈ B), w k i
    let R := fun k => ∑ i ∈ (s k).filter (fun i => x k i ∈ B), w k i
    Tendsto F atTop (𝓝 m) ∧ Moments.Lower R (ρ * m) ∧
      (0 < μ (interior B) → Moments.Lower (fun k => R k / F k) ρ) := by
  have ht := tendsto_on_continuity_set μ g hg x w hw (fun z => (hg' z).le) hc B hb hfr
  have hr := lower_on_continuity_set μ g hg x w hw (fun z => (hg' z).le) s hl B hb hfr
  refine ⟨ht, hr, fun hpos => ?_⟩
  rw [mul_comm] at hr
  apply Moments.lower_ratio hr ht
  have hi : Integrable g (μ.restrict B) :=
    hg.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  apply (integral_pos_iff_support_of_nonneg (fun z => (hg' z).le) hi).mpr
  have hs : Function.support g = Set.univ :=
    Set.eq_univ_of_forall fun z => (hg' z).ne'
  rw [hs, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  exact lt_of_lt_of_le hpos (measure_mono interior_subset)

end QuadraticTwists.Arithmetic.Transfer
