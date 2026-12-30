import Manin.GoodReduction
import Manin.ResidueTotal

/-! §3, Lemmas 3.2 and 3.3. The estimate for the trivial phase is
deduced from the same reduction fibers, even at an omitted coordinate. -/

namespace Manin
open MeasureTheory IsDedekindDomain Filter Asymptotics Set
open scoped NumberField

variable {K : Type} [Field K] [NumberField K]
    {S : Finset (HeightOneSpectrum (𝓞 K))} {V : ℕ → HeightOneSpectrum (𝓞 K)}
    {I : Type*} [Fintype I] [DecidableEq I]
    (F : I → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    (hcov : ∀ w, w ∉ S ↔ ∃ n, V n = w)
    (t : ∀ j, IdealTwist (primeModulus (F j) S))
    {X : ℕ → Type} [∀ v, MeasurableSpace (X v)]
    {μ : ∀ v, Measure (X v)} [∀ v, IsFiniteMeasure (μ v)]
    {u : ∀ v, X v → I → ℝ} {χ : ∀ v, X v → ℂ}
    (C : ∀ v, ContactCell F hcov v → Set (X v))

variable {L : ℕ → ℝ} {n : ℕ}

omit [Fintype I] [DecidableEq I] [∀ v, IsFiniteMeasure (μ v)] in
theorem reductionFibers_one (hr : ReductionFibers F hcov t C μ χ L n) :
    ReductionFibers F hcov (fun _ => .trivial) C μ (fun _ _ => 1) L n := by
  obtain ⟨D,hD,h⟩ := hr
  refine ⟨D,hD,?_⟩
  filter_upwards [h] with v hv
  intro j P hP
  have hq := zero_lt_one.trans (one_lt_placeNorm V v)
  exact branchLifts_one
    (mul_nonneg (mul_nonneg hD (pow_nonneg hq.le _)) (Real.sqrt_nonneg _)) (hv j P hP)

theorem pairedEstimates_of_goodReduction (hV : Function.Injective V)
    (ht : ∀ j, TwistBounds (t j)) (hu : ∀ v, Measurable (u v))
    (hi : ∀ v, Integrable (χ v) (μ v)) (hn : ∀ v y, ‖χ v y‖ ≤ 1)
    (hc : ∀ v i, MeasurableSet (C v i))
    (hd : ∀ v, Pairwise (fun i j => Disjoint (C v i) (C v j)))
    (hw : ∀ v i, ∀ y ∈ C v i, u v y = cellShift F hcov v i)
    (h₁ : ∀ v, ∀ y ∈ C v none, χ v y = 1)
    (hempty : ∀ v j P, (fieldRow (F j) hcov).degree v P ≠ 1 → C v (some ⟨j,P⟩) = ∅)
    (hdim : ∀ _ : I, 1 ≤ n)
    (ho : OrderFormulas (placeNorm V) (fun v => (μ v).real (C v none)) L)
    (he : ExceptionalCover μ (fun v => (⋃ i, C v i)ᶜ) (placeNorm V) n)
    (hr : ReductionFibers F hcov t C μ χ L n) :
    ((fun v => (μ v).real (C v none) - 1) =O[atTop] (fun v => (placeNorm V v)⁻¹ ^ 2)) ∧
    LocalEstimate (placeNorm V) (1 / 2) (fun j => fieldRow (F j) hcov) μ u (fun _ _ => 1) ∧
    LocalEstimate (placeNorm V) (1 / 2) (fun j => twistRow hcov (t j)) μ u χ := by
  have h := localEstimates_of_goodReduction F hcov t C hV ht hu hi hn hc hd hw h₁ hempty
    hdim ho he hr
  have hzero := localEstimates_of_goodReduction F hcov (fun _ => .trivial) C hV
    (fun _ => trivial) hu (fun _ => integrable_const (1 : ℂ)) (fun _ _ => (norm_one).le)
    hc hd hw (fun _ _ _ => rfl) hempty hdim ho he (reductionFibers_one F hcov t C hr)
  exact ⟨h.1,hzero.2,h.2⟩

end Manin
