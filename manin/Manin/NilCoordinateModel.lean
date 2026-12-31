import Manin.VolumeInputs
import Manin.PeyreTests

/-! Section 6. In the unipotent case, use Lemma 3.3 and the density argument
with the coordinate projections and the full normalized Peyre measure. -/

namespace Manin

open MeasureTheory Set
open scoped NNReal

variable {Ω : Type} {Y : Ω → Type*} [∀ v, MeasurableSpace (Y v)]
    {μ : ∀ v, Measure (Y v)} [∀ v, IsFiniteMeasure (μ v)]

theorem peyreMeasure_id (hμ : ∀ v, μ v ≠ 0) (pX M : ℝ≥0) :
    letI : ∀ v, IsProbabilityMeasure (peyreProbability (μ v)) :=
      fun v => peyreProbability_isProbabilityMeasure (hμ v)
    peyreMeasure pX M id hμ = (pX * M) • Measure.infinitePi (fun v => peyreProbability (μ v)) := by
  letI : ∀ v, IsProbabilityMeasure (peyreProbability (μ v)) :=
    fun v => peyreProbability_isProbabilityMeasure (hμ v)
  unfold peyreMeasure
  rw [Measure.map_id]

variable [∀ v, TopologicalSpace (Y v)] [∀ v, CompactSpace (Y v)] [∀ v, T2Space (Y v)]
    [∀ v, OpensMeasurableSpace (Y v)] [OpensMeasurableSpace (∀ v, Y v)]
    {K : Type} [Field K] [NumberField K] {I : Type} [Fintype I] [DecidableEq I]
    {D : Type*} [MeasurableSpace D] {ν : Measure D} {u : D → I → ℝ}
    {ξ : D → (∀ v, Y v)} {pX M : ℝ≥0}

/-- Pad a finite product by one away from the chosen places. This gives
exactly the scalar required by the coordinate density argument. -/
theorem nil_volume_of_coordinate_models (hμ : ∀ v, μ v ≠ 0)
    (T : Type) [Fintype T] (F : I → Type) [∀ j, Field (F j)]
    [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    (hM : HasProd (fun v => (μ v).real univ) (M : ℝ))
    (hu : Measurable u) (hξ : Measurable ξ)
    (h : ∀ (s : Finset Ω) (φ : ∀ v, C(Y v,ℂ)), (∀ v ∉ s, ∀ y, φ v y = 1) →
      ProductModel (K := K) T F (0 : ℤ →+ (I → ℤ)) 0 ν u (fun g => ∏ v ∈ s, φ v (ξ g v))
        ((pX : ℂ) * ∏' v, ∫ z, φ v z ∂μ v)) :
    VolumeBoxBound ν u ∧ UntwistedLimit ν ξ u (peyreMeasure pX M id hμ) volume := by
  classical
  letI : IsFiniteMeasure (peyreMeasure pX M id hμ) := finite_peyreMeasure hμ pX M id
  let p : ∀ v, C((∀ i, Y i), Y v) := fun v => ⟨fun a => a v, continuous_apply v⟩
  have hp : ∀ x y, x ≠ y → ∃ v, p v x ≠ p v y := by
    intro x y hxy
    exact not_forall.mp fun he => hxy (funext he)
  refine volumeInputs_of_productModels (K := K) T F p hp hu hξ ?_
  rintro f ⟨s, g, hg⟩
  let φ : ∀ v, C(Y v,ℂ) := fun v => if v ∈ s then g v else 1
  have h1 : ∀ v ∉ s, ∀ y, φ v y = 1 := fun v hv y => by simp [φ, hv]
  have ht (a : ∀ v, Y v) : f a = ∏ v ∈ s, φ v (a v) := by
    rw [hg]
    exact Finset.prod_congr rfl fun v hv => by simp [φ, hv, p]
  have hi := peyre_test_integral hμ pX (r := id) (ψ := fun v => ⇑(φ v)) measurable_id
    f.continuous.measurable hM (fun v _ => (φ v).continuous.measurable) h1 ht
  rw [hi, show (fun g => f (ξ g)) = (fun g => ∏ v ∈ s, φ v (ξ g v)) from funext fun g => ht (ξ g)]
  exact h s φ h1

end Manin
