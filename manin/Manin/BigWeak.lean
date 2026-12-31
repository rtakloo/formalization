import Manin.BigWeakProduct
import Manin.BigBump
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Probability.ConditionalProbability

/-! Proposition 11.1. Compact cutoff tests and convergence of total mass
give weak convergence to a Radon probability, even on a noncompact finite
product. Conditional ball laws are allowed to be zero for small radii. -/
namespace Manin

open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction

noncomputable def bigWeakMeasure {Z : Type*} [MeasurableSpace Z] (Q : Measure Z)
    [IsFiniteMeasure Q] : FiniteMeasure Z := ⟨Q,inferInstance⟩

section Cutoff
variable {Z : Type*} [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z]

omit [T2Space Z] in
theorem big_weak_cutoff (Q : Measure Z) [IsFiniteMeasure Q] (f : Z →ᵇ ℝ)
    {b : Z → ℝ} (hc : Continuous b) (hk : HasCompactSupport b) (hb : ∀ z, b z ≤ 1) :
    |(∫ z, f z ∂Q) - ∫ z, f z * b z ∂Q| ≤ ‖f‖ * (Q.real univ - ∫ z, b z ∂Q) := by
  have hi := hc.integrable_of_hasCompactSupport (μ := Q) hk
  have ht : Integrable (fun z => f z * b z) Q :=
    (f.continuous.mul hc).integrable_of_hasCompactSupport (hk.mul_left (f := ⇑f))
  rw [← Real.norm_eq_abs,← integral_sub (f.integrable Q) ht]
  have hj := ((integrable_const (1 : ℝ)).sub hi).const_mul ‖f‖
  refine (norm_integral_le_of_norm_le hj (Eventually.of_forall fun z => ?_)).trans_eq ?_
  · change ‖f z - f z * b z‖ ≤ ‖f‖ * (1 - b z)
    rw [show f z - f z * b z = f z * (1 - b z) by rw [mul_sub,mul_one],norm_mul,
      Real.norm_of_nonneg (sub_nonneg.mpr (hb z))]
    exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (sub_nonneg.mpr (hb z))
  · rw [integral_const_mul]
    simp only [Pi.sub_apply]
    rw [integral_sub (integrable_const (1 : ℝ)) hi,
      integral_const,smul_eq_mul,mul_one]

theorem big_weak_of_compact [LocallyCompactSpace Z] {J : Type*} {l : Filter J}
    {ν : J → Measure Z} [∀ j, IsFiniteMeasure (ν j)] (P : Measure Z)
    [IsProbabilityMeasure P] [Measure.InnerRegularCompactLTTop P]
    (hm : Tendsto (fun j => (ν j).real univ) l (𝓝 1))
    (ht : ∀ f : Z → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun j => ∫ z, f z ∂ν j) l (𝓝 (∫ z, f z ∂P))) :
    Tendsto (fun j => bigWeakMeasure (ν j)) l
      (𝓝 (bigWeakMeasure P)) := by
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  change Tendsto (fun j => ∫ z, f z ∂ν j) l (𝓝 (∫ z, f z ∂P))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (2 * ‖f‖ + 2)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : δ * (2 * ‖f‖ + 2) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨b,hc,hk,hb,hbp⟩ := big_local_bump P hδ
  have hw := (hm.sub (ht b hc hk)).const_mul ‖f‖
  have hs : ‖f‖ * (1 - ∫ z, b z ∂P) ≤ ‖f‖ * δ :=
    mul_le_mul_of_nonneg_left (by linarith only [hbp]) (norm_nonneg _)
  have hlt := hs.trans_lt (lt_add_of_pos_right _ hδ)
  have ht' := ht (fun z => f z * b z) (f.continuous.mul hc) (hk.mul_left (f := ⇑f))
  filter_upwards [hw.eventually (gt_mem_nhds hlt),Metric.tendsto_nhds.mp ht' δ hδ]
    with j hj hclose
  have hleft := (big_weak_cutoff (ν j) f hc hk (fun z => (hb z).2)).trans_lt hj
  have hright := big_weak_cutoff P f hc hk (fun z => (hb z).2)
  rw [measureReal_univ_eq_one] at hright
  rw [Real.dist_eq] at hclose ⊢
  rw [abs_lt] at hclose hleft ⊢
  rw [abs_le] at hright
  constructor <;> linarith only [hleft.1,hleft.2,hclose.1,hclose.2,hright.1,hright.2,hs,he]

end Cutoff

variable {ι : Type*} [Fintype ι] {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] [∀ i, T2Space (Y i)] [∀ i, LocallyCompactSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, OpensMeasurableSpace (Y i)]
    [OpensMeasurableSpace (∀ i, Y i)]
    (P : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (P i)]
    [Measure.InnerRegularCompactLTTop (Measure.pi P)]

theorem big_weak_product {J : Type*} {l : Filter J}
    {ν : J → Measure (∀ i, Y i)} [∀ j, IsFiniteMeasure (ν j)]
    (ht : ∀ (s : Finset ι) (f : ∀ i, Y i →ᵇ ℝ), (∀ i ∈ s, ∀ x, 0 ≤ f i x) →
      Tendsto (fun j => ∫ y, ∏ i ∈ s, f i (y i) ∂ν j) l
        (𝓝 (∏ i ∈ s, ∫ z, f i z ∂P i))) :
    Tendsto (fun j => bigWeakMeasure (ν j)) l
      (𝓝 (bigWeakMeasure (Measure.pi P))) := by
  refine big_weak_of_compact (Measure.pi P) ?_ (fun _ => big_compact_of_products P ht)
  simpa only [Finset.prod_empty,integral_const,smul_eq_mul,mul_one] using
    ht ∅ (fun _ => 1) (by simp)

/-- Take the finite index type to be the subtype of a prescribed finite
set of places. The empty test also forces eventual positivity and finiteness
of the original ball volumes. -/
theorem big_weak_balls {G : Type*} [MeasurableSpace G] (μ : Measure G) (H : G → ℝ)
    {π : G → (∀ i, Y i)} (hπ : Measurable π)
    (ht : ∀ (s : Finset ι) (f : ∀ i, Y i →ᵇ ℝ), (∀ i ∈ s, ∀ x, 0 ≤ f i x) →
      Tendsto (fun B : ℝ => (∫ g in {g | H g ≤ B}, ∏ i ∈ s, f i (π g i) ∂μ) /
        μ.real {g | H g ≤ B}) atTop (𝓝 (∏ i ∈ s, ∫ z, f i z ∂P i))) :
    (∀ᶠ B : ℝ in atTop, IsProbabilityMeasure ((ProbabilityTheory.cond μ {g | H g ≤ B}).map π)) ∧
    Tendsto (fun B : ℝ => bigWeakMeasure ((ProbabilityTheory.cond μ {g | H g ≤ B}).map π)) atTop
      (𝓝 (bigWeakMeasure (Measure.pi P))) := by
  constructor
  · have hm : Tendsto (fun B : ℝ => μ.real {g | H g ≤ B} / μ.real {g | H g ≤ B})
        atTop (𝓝 1) := by
      simpa only [Finset.prod_empty,setIntegral_const,smul_eq_mul,mul_one] using
        ht ∅ (fun _ => 1) (by simp)
    filter_upwards [hm.eventually (lt_mem_nhds zero_lt_one)] with B hB
    have hn : μ {g | H g ≤ B} ≠ 0 := by
      intro hz
      simp [measureReal_def,hz] at hB
    have hf : μ {g | H g ≤ B} ≠ ⊤ := by
      intro hz
      simp [measureReal_def,hz] at hB
    letI := ProbabilityTheory.cond_isProbabilityMeasure_of_finite hn hf
    exact isProbabilityMeasure_map hπ.aemeasurable
  · refine big_weak_product P (ν := fun B : ℝ =>
      (ProbabilityTheory.cond μ {g | H g ≤ B}).map π) ?_
    intro s f hn
    have hm : Measurable (fun y : ∀ i, Y i => ∏ i ∈ s, f i (y i)) :=
      Finset.measurable_prod _ fun i _ => (f i).continuous.measurable.comp (measurable_pi_apply i)
    refine (ht s f hn).congr' (Eventually.of_forall fun B => ?_)
    change (∫ g in {g | H g ≤ B}, ∏ i ∈ s, f i (π g i) ∂μ) / μ.real {g | H g ≤ B} =
      ∫ y, ∏ i ∈ s, f i (y i) ∂(ProbabilityTheory.cond μ {g | H g ≤ B}).map π
    rw [integral_map hπ.aemeasurable hm.aestronglyMeasurable,
      ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
    simp only [measureReal_def,div_eq_mul_inv,mul_comm]

/-- Apply the finite-product result at a fixed set of places from a
family of product limits indexed by the original set of all places. -/
theorem big_weak_places {Ω G : Type*} [MeasurableSpace G] {X : Ω → Type*}
    [∀ v, TopologicalSpace (X v)] [∀ v, T2Space (X v)] [∀ v, LocallyCompactSpace (X v)]
    [∀ v, MeasurableSpace (X v)] [∀ v, OpensMeasurableSpace (X v)]
    (m : ∀ v, Measure (X v)) [∀ v, IsProbabilityMeasure (m v)]
    (μ : Measure G) (H : G → ℝ) (π : ∀ v, G → X v) (hπ : ∀ v, Measurable (π v))
    (ht : ∀ (t : Finset Ω) (f : ∀ v, X v →ᵇ ℝ), (∀ v ∈ t, ∀ x, 0 ≤ f v x) →
      Tendsto (fun B : ℝ => (∫ g in {g | H g ≤ B}, ∏ v ∈ t, f v (π v g) ∂μ) /
        μ.real {g | H g ≤ B}) atTop (𝓝 (∏ v ∈ t, ∫ z, f v z ∂m v)))
    (s : Finset Ω) [OpensMeasurableSpace (∀ i : s, X i)]
    [Measure.InnerRegularCompactLTTop (Measure.pi (fun i : s => m i))] :
    let p := fun g (i : s) => π i g
    (∀ᶠ B : ℝ in atTop, IsProbabilityMeasure ((ProbabilityTheory.cond μ {g | H g ≤ B}).map p)) ∧
    Tendsto (fun B : ℝ => bigWeakMeasure ((ProbabilityTheory.cond μ {g | H g ≤ B}).map p)) atTop
      (𝓝 (bigWeakMeasure (Measure.pi (fun i : s => m i)))) := by
  classical
  intro p
  refine big_weak_balls (Y := fun i : s => X i) (fun i : s => m i) μ H
    (π := p) (measurable_pi_lambda _ (fun i => hπ i)) ?_
  intro t f hn
  let e : ↥s ↪ Ω := ⟨Subtype.val,Subtype.val_injective⟩
  let g : ∀ v, X v →ᵇ ℝ := fun v => if h : v ∈ s then f ⟨v,h⟩ else 1
  have he (i : s) : g (e i) = f i := by
    change g i.val = f i
    simp [g,i.property]
  have hnn : ∀ v ∈ t.map e, ∀ x, 0 ≤ g v x := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hv
    rw [he]
    exact hn i hi
  simpa only [Finset.prod_map,he] using ht (t.map e) g hnn

end Manin
