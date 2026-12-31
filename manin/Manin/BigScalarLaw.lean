import Manin.BigWeak
import Manin.BigProductDensity
import Manin.BigStageTests

/-! Proposition 11.2. Pass the finite marginal limit of Proposition
11.1 to a chosen compactification of each local fiber. -/
namespace Manin
open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction

variable {Ω D : Type*} [MeasurableSpace D]
    {X Y : Ω → Type*} [∀ v, TopologicalSpace (X v)] [∀ v, MeasurableSpace (X v)]
    [∀ v, BorelSpace (X v)] [∀ v, SecondCountableTopology (X v)]
    [∀ v, TopologicalSpace (Y v)] [∀ v, MeasurableSpace (Y v)]
    [∀ v, BorelSpace (Y v)]
    (P : ∀ v, Measure (X v)) [∀ v, IsProbabilityMeasure (P v)]
    {π : ∀ v, D → X v} (hπ : ∀ v, Measurable (π v))
    (e : ∀ v, C(X v,Y v)) {μ : Measure D} {H : D → ℝ}

include hπ in
theorem big_compact_moments (s : Finset Ω) (f : ∀ v, Y v →ᵇ ℝ)
    (ht : Tendsto (fun B : ℝ =>
      bigWeakMeasure ((ProbabilityTheory.cond μ {g | H g ≤ B}).map (fun g (i : s) => π i g)))
      atTop (𝓝 (bigWeakMeasure (Measure.pi (fun i : s => P i))))) :
    Tendsto (fun B : ℝ => (∫ g in {g | H g ≤ B}, ∏ v ∈ s, f v (e v (π v g)) ∂μ) /
      μ.real {g | H g ≤ B}) atTop (𝓝 (∏ v ∈ s, ∫ z, f v z ∂(P v).map (e v))) := by
  let k : ∀ i : s, X i →ᵇ ℝ := fun i => (f i).compContinuous (e i)
  let p := fun g (i : s) => π i g
  have hp : Measurable p := measurable_pi_lambda _ fun i => hπ i
  let F : (∀ i : s, X i) →ᵇ ℝ :=
    ∏ i : s, (k i).compContinuous ⟨fun x => x i,continuous_apply i⟩
  have he (x : ∀ i : s, X i) : F x = ∏ i : s, k i (x i) := by
    classical
    unfold F
    generalize (Finset.univ : Finset ↥s) = t
    induction t using Finset.induction_on with
    | empty => rw [Finset.prod_empty,Finset.prod_empty]; rfl
    | @insert i t hi ih =>
      rw [Finset.prod_insert hi,Finset.prod_insert hi,BoundedContinuousFunction.mul_apply,ih]
      rfl
  have he' (g : D) : F (p g) = ∏ v ∈ s, f v (e v (π v g)) := by
    rw [he]
    exact (Finset.prod_subtype (p := fun v => v ∈ s) s (fun _ => Iff.rfl)
      (fun v => f v (e v (π v g)))).symm
  have hlim := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp ht F
  change Tendsto (fun B : ℝ =>
    ∫ x, F x ∂(ProbabilityTheory.cond μ {g | H g ≤ B}).map p)
    atTop (𝓝 (∫ x, F x ∂Measure.pi (fun i : s => P i))) at hlim
  have hvalue : (∫ x, F x ∂Measure.pi (fun i : s => P i)) =
      ∏ v ∈ s, ∫ z, f v z ∂(P v).map (e v) := by
    simp_rw [he]
    rw [(big_pi_integral (fun i : s => P i) (fun i => ⇑(k i))
      (fun i => (k i).integrable (P i))).2,
      Finset.prod_subtype (p := fun v => v ∈ s) s (fun _ => Iff.rfl)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [integral_map (e i).continuous.measurable.aemeasurable
      (f i).continuous.measurable.aestronglyMeasurable]
    rfl
  rw [hvalue] at hlim
  refine hlim.congr' (Eventually.of_forall fun B => ?_)
  dsimp only
  rw [integral_map hp.aemeasurable F.continuous.measurable.aestronglyMeasurable,
    ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  simp only [he',measureReal_def,div_eq_mul_inv,mul_comm]

include hπ in
theorem big_scalar_of_marginals [∀ v, CompactSpace (Y v)] [∀ v, T2Space (Y v)]
    [OpensMeasurableSpace (∀ v, Y v)]
    (ht : ∀ s : Finset Ω, Tendsto (fun B : ℝ =>
      bigWeakMeasure ((ProbabilityTheory.cond μ {g | H g ≤ B}).map (fun g (i : s) => π i g)))
      atTop (𝓝 (bigWeakMeasure (Measure.pi (fun i : s => P i))))) :
    letI : ∀ v, IsProbabilityMeasure ((P v).map (e v)) :=
      fun v => isProbabilityMeasure_map (e v).continuous.measurable.aemeasurable
    ScalarStageTests (fun v => (P v).map (e v)) (fun g v => e v (π v g))
      (fun B : ℝ => ProbabilityTheory.cond μ {g | H g ≤ B}) atTop 1 := by
  letI : ∀ v, IsProbabilityMeasure ((P v).map (e v)) :=
    fun v => isProbabilityMeasure_map (e v).continuous.measurable.aemeasurable
  exact big_scalar_stage_of_balls (μ := μ) (W := fun B : ℝ => {g | H g ≤ B})
    (fun v => (P v).map (e v))
    (measurable_pi_lambda _ fun v => (e v).continuous.measurable.comp (hπ v))
    (fun s f _ => big_compact_moments P hπ e s f (ht s))

end Manin
