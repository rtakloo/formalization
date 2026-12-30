import Manin.PairedReduction
import Manin.FieldLimit

/-! §3. Geometric data shared by the two adelic applications. Reference
sets are specified separately to let the global measure use those sets. -/

namespace Manin
open MeasureTheory Filter Topology Asymptotics IsDedekindDomain
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))}
    {V : ℕ → HeightOneSpectrum (𝓞 K)} {I : Type*} [Fintype I] [DecidableEq I]
    (F : I → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    (hcov : ∀ w, w ∉ S ↔ ∃ n, V n = w)
    (t : ∀ j, IdealTwist (primeModulus (F j) S))
    {X : ℕ → Type} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsFiniteMeasure (μ i)] {R : ∀ i, Set (X i)}
    {u : ∀ i, X i → I → ℝ} {χ : ∀ i, X i → ℂ}

def PlaceData (μ : ∀ i, Measure (X i)) (R : ∀ i, Set (X i))
    (u : ∀ i, X i → I → ℝ) (χ : ∀ i, X i → ℂ) : Prop :=
  ∃ (C : ∀ v, ContactCell F hcov v → Set (X v)) (n : ℕ) (L : ℕ → ℝ),
    (∀ v, C v none = R v) ∧
    (∀ v i, MeasurableSet (C v i)) ∧
    (∀ v, Pairwise (fun i j => Disjoint (C v i) (C v j))) ∧
    (∀ v i, ∀ y ∈ C v i, u v y = cellShift F hcov v i) ∧
    (∀ v, ∀ y ∈ C v none, χ v y = 1) ∧
    (∀ v j P, (fieldRow (F j) hcov).degree v P ≠ 1 → C v (some ⟨j,P⟩) = ∅) ∧
    (∀ _ : I, 1 ≤ n) ∧
    OrderFormulas (placeNorm V) (fun v => (μ v).real (C v none)) L ∧
    ExceptionalCover μ (fun v => (⋃ i, C v i)ᶜ) (placeNorm V) n ∧
    ReductionFibers F hcov t C μ χ L n

theorem localInputs_of_placeData (hV : Function.Injective V)
    (ht : ∀ j, TwistBounds (t j)) (hu : ∀ v, Measurable (u v))
    (hm : ∀ v, Measurable (χ v)) (hχ : ∀ v y, ‖χ v y‖ = 1)
    (hg : PlaceData F hcov t μ R u χ) :
    (∀ v, ∀ y ∈ R v, u v y = 0) ∧ (∀ v, ∀ y ∈ R v, χ v y = 1) ∧
    ((fun v => (μ v).real (R v) - 1) =O[atTop]
      (fun v => placeNorm V v ^ (-(1 + (1 / 2 : ℝ))))) ∧
    LocalEstimate (placeNorm V) (1 / 2) (fun j => fieldRow (F j) hcov) μ u (fun _ _ => 1) ∧
    LocalEstimate (placeNorm V) (1 / 2) (fun j => twistRow hcov (t j)) μ u χ := by
  obtain ⟨C,n,L,hR,hc,hd,hw,h₁,hempty,hdim,ho,he,hr⟩ := hg
  obtain ⟨ha,he₀,het⟩ := pairedEstimates_of_goodReduction F hcov t C hV ht hu
    (integrable_unit_phase hm hχ) (fun v y => (hχ v y).le) hc hd hw h₁ hempty hdim ho he hr
  simp only [hR] at ha h₁
  refine ⟨?_,h₁,isBigO_placeNorm_of_inv_sq ha,he₀,het⟩
  intro v
  rw [← hR v]
  exact hw v none

omit [Fintype I] [∀ i, IsFiniteMeasure (μ i)] in
theorem summable_of_placeData (hV : Function.Injective V) (hg : PlaceData F hcov t μ R u χ) :
    Summable (fun i => ‖(μ i).real (R i) - 1‖) := by
  obtain ⟨C,n,L,hR,_,_,_,_,_,_,ho,_,_⟩ := hg
  have ha := (estimate_of_orderFormulas (tendsto_inv_placeNorm hV) ho).1
  simp only [hR] at ha
  exact summable_prime_reference_errors hV (by norm_num : 0 < (1 / 2 : ℝ))
    (isBigO_placeNorm_of_inv_sq ha)

end Manin
