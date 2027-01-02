import Manin.HomPeriod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.NNReal.Basic

/-! A finite-cover averaging step for the period argument of §14.  The finite
set of cover components and their probabilities may change with the index.
The geometric identification of those components with the manuscript's
stabilizer quotients is separate data. -/

namespace Manin

open Filter MeasureTheory Topology
open scoped ENNReal

variable {C Q R : Type*} [MeasurableSpace Q] [MeasurableSpace R]

/-- A finite family of weighted pushforward measures with weights summing to
one.  The component set and weights may vary along the sequence; this does
not assert that any source or full measure is a probability measure. -/
structure HomCoverMeasures (C Q R : Type*) [MeasurableSpace Q] [MeasurableSpace R] where
  components : ℕ → Finset C
  weight : ℕ → C → NNReal
  source : ℕ → C → Measure R
  projection : ℕ → C → R → Q
  full : ℕ → Measure Q
  measurable_projection : ∀ i c, Measurable (projection i c)
  full_eq : ∀ i, full i = ∑ c ∈ components i,
    (weight i c) • Measure.map (projection i c) (source i c)
  weight_sum : ∀ i, ∑ c ∈ components i, (weight i c : ℝ) = 1

theorem hom_cover_integral_eq_sum (D : HomCoverMeasures C Q R)
    (f : ℕ → Q → ℝ) (hf : ∀ i c, c ∈ D.components i →
      Integrable (f i) (Measure.map (D.projection i c) (D.source i c)))
    (hfm : ∀ i, StronglyMeasurable (f i)) (i : ℕ) :
    (∫ q, f i q ∂D.full i) =
      ∑ c ∈ D.components i, (D.weight i c : ℝ) *
        ∫ r, f i (D.projection i c r) ∂D.source i c := by
  rw [D.full_eq i, integral_finset_sum_measure]
  · refine Finset.sum_congr rfl ?_
    intro c hc
    rw [integral_smul_nnreal_measure,
      integral_map_of_stronglyMeasurable (D.measurable_projection i c) (hfm i)]
    rfl
  · intro c hc
    exact (hf i c hc).smul_measure_nnreal

/-- An average with nonnegative weights of total mass one inherits a uniform
error bound, even when the finite set of components changes. -/
theorem hom_cover_weighted_bound {S : Finset C} {w : C → NNReal} {a : C → ℝ}
    {m ε : ℝ} (hw : ∑ c ∈ S, (w c : ℝ) = 1)
    (hε : ∀ c ∈ S, |a c - m| ≤ ε) :
    |(∑ c ∈ S, (w c : ℝ) * a c) - m| ≤ ε := by
  have hdiff : (∑ c ∈ S, (w c : ℝ) * a c) - m =
      ∑ c ∈ S, (w c : ℝ) * (a c - m) := by
    calc
      (∑ c ∈ S, (w c : ℝ) * a c) - m =
          (∑ c ∈ S, (w c : ℝ) * a c) - (∑ c ∈ S, (w c : ℝ)) * m := by rw [hw]; ring
      _ = ∑ c ∈ S, (w c : ℝ) * (a c - m) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro c hc
        ring
  rw [hdiff]
  calc
    |∑ c ∈ S, (w c : ℝ) * (a c - m)| ≤
        ∑ c ∈ S, |(w c : ℝ) * (a c - m)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ c ∈ S, (w c : ℝ) * |a c - m| := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]
    _ ≤ ∑ c ∈ S, (w c : ℝ) * ε := by
      apply Finset.sum_le_sum
      intro c hc
      exact mul_le_mul_of_nonneg_left (hε c hc) (NNReal.coe_nonneg _)
    _ = ε := by rw [← Finset.sum_mul, hw, one_mul]

/-- Uniform convergence of the cover periods for every component available at
index `i` implies convergence of their normalized finite averages. -/
theorem hom_cover_weighted_tendsto (D : HomCoverMeasures C Q R)
    (a : ℕ → C → ℝ) (m : ℝ)
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ i : ℕ in atTop,
      ∀ c ∈ D.components i, |a i c - m| ≤ ε) :
    Tendsto (fun i => ∑ c ∈ D.components i, (D.weight i c : ℝ) * a i c)
      atTop (𝓝 m) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ha (ε / 2) (half_pos hε)] with i hi
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hom_cover_weighted_bound (D.weight_sum i) hi) (half_lt_self hε)

/-- The sequential form used in Theorem 14.4 forces uniform convergence even
when the cover components vary with `i`: an arbitrary bad component can be
selected at every bad index.  Normalization ensures each component set is
nonempty, so the selection is defined at all indices. -/
theorem hom_cover_uniform_of_sequential (D : HomCoverMeasures C Q R)
    (a : ℕ → C → ℝ) (m : ℝ)
    (hseq : ∀ σ : ℕ → C, (∀ i, σ i ∈ D.components i) →
      Tendsto (fun i => a i (σ i)) atTop (𝓝 m))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ c ∈ D.components i, |a i c - m| ≤ ε := by
  classical
  have hne (i : ℕ) : (D.components i).Nonempty := by
    by_contra hn
    simp only [Finset.not_nonempty_iff_eq_empty] at hn
    have hw := D.weight_sum i
    simp [hn] at hw
  let σ : ℕ → C := fun i =>
    if hb : ∃ c ∈ D.components i, ε < |a i c - m| then
      Classical.choose hb else (hne i).choose
  have hσ (i : ℕ) : σ i ∈ D.components i := by
    by_cases hb : ∃ c ∈ D.components i, ε < |a i c - m|
    · simpa [σ, hb] using (Classical.choose_spec hb).1
    · simpa [σ, hb] using (hne i).choose_spec
  have hσbad (i : ℕ) (hb : ∃ c ∈ D.components i, ε < |a i c - m|) :
      ε < |a i (σ i) - m| := by
    simpa [σ, hb] using (Classical.choose_spec hb).2
  have hsmall : ∀ᶠ i : ℕ in atTop, |a i (σ i) - m| < ε := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (hseq σ hσ)) ε hε
  by_contra hnot
  have hbad : ∃ᶠ i : ℕ in atTop, ∃ c ∈ D.components i, ε < |a i c - m| := by
    refine (Filter.not_eventually.mp hnot).mono ?_
    intro i hi
    push_neg at hi
    exact hi
  obtain ⟨i, hi, hj⟩ := ((hbad.mono fun i hi => hσbad i hi).and_eventually hsmall).exists
  exact lt_asymm hi hj

/-- The cover-level sequential criterion implies convergence of the full
period through the explicit measure decomposition.  This is the final finite
averaging step; it does not assert the cover-level Gorodnik--Oh conclusion. -/
theorem hom_cover_period_tendsto_of_sequential (D : HomCoverMeasures C Q R)
    (f : ℕ → Q → ℝ) (m : ℝ)
    (hf : ∀ i c, c ∈ D.components i →
      Integrable (f i) (Measure.map (D.projection i c) (D.source i c)))
    (hfm : ∀ i, StronglyMeasurable (f i))
    (hseq : ∀ σ : ℕ → C, (∀ i, σ i ∈ D.components i) →
      Tendsto (fun i => ∫ r, f i (D.projection i (σ i) r) ∂D.source i (σ i))
        atTop (𝓝 m)) :
    Tendsto (fun i => ∫ q, f i q ∂D.full i) atTop (𝓝 m) := by
  have ht := hom_cover_weighted_tendsto D
    (fun i c => ∫ r, f i (D.projection i c r) ∂D.source i c) m
    (fun ε hε => hom_cover_uniform_of_sequential D
      (fun i c => ∫ r, f i (D.projection i c r) ∂D.source i c) m hseq ε hε)
  convert ht using 1
  ext i
  exact hom_cover_integral_eq_sum D f hf hfm i

/-- The cover-level period limit, uniform over the components present at each
index, gives the full quotient period.  The equality `full_eq` is a measure
identity rather than an assumed identity of period values. -/
theorem hom_cover_period_tendsto (D : HomCoverMeasures C Q R)
    (f : ℕ → Q → ℝ) (m : ℝ)
    (hf : ∀ i c, c ∈ D.components i →
      Integrable (f i) (Measure.map (D.projection i c) (D.source i c)))
    (hfm : ∀ i, StronglyMeasurable (f i))
    (hcover : ∀ ε : ℝ, 0 < ε → ∀ᶠ i : ℕ in atTop,
      ∀ c ∈ D.components i,
        |(∫ r, f i (D.projection i c r) ∂D.source i c) - m| ≤ ε) :
    Tendsto (fun i => ∫ q, f i q ∂D.full i) atTop (𝓝 m) := by
  convert hom_cover_weighted_tendsto D
    (fun i c => ∫ r, f i (D.projection i c r) ∂D.source i c) m hcover using 1
  ext i
  exact hom_cover_integral_eq_sum D f hf hfm i

/-- A specialization of the preceding theorem to the actual `homPeriod`
definition.  A common quotient chart `Q` is used; the identification of the
varying manuscript quotients with such charts is still geometric data. -/
theorem homPeriod_tendsto_of_cover {G H A : Type*} [Group G] [Group H]
    [AddCommGroup A] (ι : H →* G) (L : H →* Multiplicative A)
    (D : HomCoverMeasures C Q R) (π : ℕ → Measure Q)
    (s : ℕ → Q → L.ker) (Ψ : ℕ → G → ℝ) (g : ℕ → G) (m : ℝ)
    (hπ : ∀ i, π i = D.full i)
    (hf : ∀ i c, c ∈ D.components i →
      Integrable (fun q => Ψ i (ι (s i q).val * g i))
        (Measure.map (D.projection i c) (D.source i c)))
    (hfm : ∀ i, StronglyMeasurable (fun q => Ψ i (ι (s i q).val * g i)))
    (hcover : ∀ ε : ℝ, 0 < ε → ∀ᶠ i : ℕ in atTop,
      ∀ c ∈ D.components i,
        |(∫ r, Ψ i (ι (s i (D.projection i c r)).val * g i) ∂D.source i c) - m| ≤ ε) :
    Tendsto (fun i => homPeriod ι L (π i) (s i) (Ψ i) (g i)) atTop (𝓝 m) := by
  have ht := hom_cover_period_tendsto D
    (fun i q => Ψ i (ι (s i q).val * g i)) m hf hfm hcover
  convert ht using 1
  ext i
  simp only [homPeriod, hπ i]

/-- The sequential form of the cover limit implies convergence of the full
`homPeriod`.  The component choice is allowed to depend on `i`, as required
when the stabilizers vary along the sequence. -/
theorem homPeriod_tendsto_of_cover_sequential {G H A : Type*} [Group G] [Group H]
    [AddCommGroup A] (ι : H →* G) (L : H →* Multiplicative A)
    (D : HomCoverMeasures C Q R) (π : ℕ → Measure Q)
    (s : ℕ → Q → L.ker) (Ψ : ℕ → G → ℝ) (g : ℕ → G) (m : ℝ)
    (hπ : ∀ i, π i = D.full i)
    (hf : ∀ i c, c ∈ D.components i →
      Integrable (fun q => Ψ i (ι (s i q).val * g i))
        (Measure.map (D.projection i c) (D.source i c)))
    (hfm : ∀ i, StronglyMeasurable (fun q => Ψ i (ι (s i q).val * g i)))
    (hseq : ∀ σ : ℕ → C, (∀ i, σ i ∈ D.components i) →
      Tendsto (fun i =>
        ∫ r, Ψ i (ι (s i (D.projection i (σ i) r)).val * g i)
          ∂D.source i (σ i)) atTop (𝓝 m)) :
    Tendsto (fun i => homPeriod ι L (π i) (s i) (Ψ i) (g i)) atTop (𝓝 m) := by
  apply homPeriod_tendsto_of_cover ι L D π s Ψ g m hπ hf hfm
  intro ε hε
  exact hom_cover_uniform_of_sequential D
    (fun i c => ∫ r, Ψ i (ι (s i (D.projection i c r)).val * g i) ∂D.source i c)
    m hseq ε hε

end Manin
