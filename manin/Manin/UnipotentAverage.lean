import Manin.StageInduction
import Manin.SlicePhase
import Manin.SliceRepresentative

/-! Conditional Proposition 6.1. The hypotheses for a nontrivial
character involve no limit, test function on the product or list
of places. The Hilbert space is the actual L² of the quotient. -/

namespace Manin
open MeasureTheory Filter Topology
open scoped Classical

variable {ι J D X : Type*} {Y : ι → Type*}
    [∀ v, TopologicalSpace (Y v)] [∀ v, MeasurableSpace (Y v)]
    [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace D]
    [CompactSpace X] [BorelSpace X]
    (m : ∀ v, Measure (Y v)) [∀ v, IsProbabilityMeasure (m v)]
    {π : Measure X} [IsProbabilityMeasure π] {x : D → X} {y : D → (∀ v, Y v)}
    {ν : J → Measure D} {l : Filter J} {c : ℝ}

/-- The product operators preserve continuous representatives carrying
the same character. Only individual places enter the measure splitting. -/
def PhaseSlices {G : Type*} (π : Measure X) [IsProbabilityMeasure π]
    (x : D → X) (y : D → (∀ v, Y v)) (ν : J → Measure D)
    (R : G → X → X) (K : C(X,ℂ)) : Prop :=
  ∃ (χ : G → ℂ) (Ω : ∀ v, Set (Y v)) (ρ : ℝ) (bad : Finset ι)
    (A : ∀ v, Y v → Lp ℂ 2 π → Lp ℂ 2 π) (P : Finset ι → Lp ℂ 2 π → Prop),
    (∀ v, MeasurableSet (Ω v)) ∧ (¬ Summable (fun v => (m v).real (Ω v))) ∧
    0 ≤ ρ ∧ ρ < 1 ∧ P ∅ (ContinuousMap.toLp 2 π ℂ K) ∧
    (∀ v ∉ bad, IsLocallyConstant (A v)) ∧
    (∀ v ∉ bad, ∀ S : Finset ι, v ∉ S → ∀ w, P S w → ∀ a : Y v,
      P (insert v S) (A v a w) ∧
      (a ∈ Ω v → ‖A v a w‖ ≤ ρ * ‖w‖) ∧ (a ∉ Ω v → ‖A v a w‖ ≤ ‖w‖)) ∧
    (∀ g, ‖χ g‖ = 1) ∧ (∃ g, χ g ≠ 1) ∧
    (∀ S w, P S w → ∃ f : C(X,ℂ), w = ContinuousMap.toLp 2 π ℂ f ∧
      ∀ g r, f (R g r) = χ g * f r) ∧
    ∀ i, ∀ v ∉ bad, SliceSplit (ν i) x y (fun w => ⇑(sliceRep π w)) A P v

variable [π.IsOpenPosMeasure] [∀ i, IsFiniteMeasure (ν i)]
    [∀ v, CompactSpace (Y v)] [OpensMeasurableSpace (∀ v, Y v)]

theorem phase_limit_of_slices {G : Type*} {R : G → X → X} {K : C(X,ℂ)}
    (hc : 0 ≤ c) (hx : Measurable x) (hy : Measurable y)
    (hR : ∀ g, MeasurePreserving (R g) π π)
    (hp : PhaseSlices m π x y ν R K) (ht : LowerStageTests m π x y ν l c R)
    (h : (∀ v, Y v) → ℂ) (B : Finset ι) (hh : Continuous h) (hd : DependsOn h (↑B : Set ι)) :
    Tendsto (fun i => ∫ u, K (x u) * h (y u) ∂ν i) l
      (𝓝 ((c : ℂ) * (∫ w, K w ∂π) * (∫ a, h a ∂Measure.infinitePi m))) := by
  obtain ⟨χ,Ω,ρ,bad,A,P,hm,hdiv,hρ,hρ₁,hΦ,hA,hstep,hχ,hne,he,hs⟩ := hp
  have hrep (S w) (hw : P S w) : Continuous (sliceRep π w) ∧
      (‖w‖ ^ 2 = ∫ r, ‖sliceRep π w r‖ ^ 2 ∂π) ∧
      ∀ g r, sliceRep π w (R g r) = χ g * sliceRep π w r := by
    obtain ⟨f,rfl,hf⟩ := he S w hw
    rw [sliceRep_toLp]
    exact ⟨f.continuous,norm_sq_toLp_two π f,hf⟩
  simpa only [sliceRep_toLp] using slice_phase_limit m (fun w => ⇑(sliceRep π w))
    hc hx hy hh hd hm hdiv hρ hρ₁ hΦ hA hstep hχ hne hR hrep hs ht

theorem averaging_of_phase_slices [∀ v, T2Space (Y v)]
    {H : ℕ → Type*} (R : ∀ n, H n → X → X) (T : ℕ → Set C(X,ℂ)) {d : ℕ}
    (hx : Measurable x) (hy : Measurable y) (hc : 0 ≤ c) (hs : ScalarStageTests m y ν l c)
    (htrans : ∀ w z, ∃ g, R 0 g w = z) (hlast : ∀ g w, R d g w = w)
    (hR : ∀ n < d, ∀ g, MeasurePreserving (R n g) π π)
    (hspan : ∀ n < d, stageInvariant (R (n + 1)) ⊆
      closure (Submodule.span ℂ (stageInvariant (R n) ∪ T n) : Set C(X,ℂ)))
    (hph : ∀ n < d, ∀ K ∈ T n, PhaseSlices m π x y ν (R n) K)
    {K : X → ℂ} {h : (∀ v, Y v) → ℂ} (hK : Continuous K) (hh : Continuous h) :
    Tendsto (fun i => ∫ u, K (x u) * h (y u) ∂ν i) l
      (𝓝 ((c : ℂ) * (∫ w, K w ∂π) * (∫ a, h a ∂Measure.infinitePi m))) :=
  averaging_of_stage_induction m R T hx hy hs htrans hspan
    (fun n hn ht F hF => phase_limit_of_slices m hc hx hy (hR n hn) (hph n hn F hF) ht)
    hlast hK hh

end Manin
