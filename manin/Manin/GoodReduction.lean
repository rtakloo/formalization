import Manin.LocalModels
import Manin.LocalReduction
import Manin.ResidueCounts

/-! §3, Lemma 3.2. From good reduction data on the component fields
to the reference mass and contact estimates for a given phase. -/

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

def ReductionFibers (μ : ∀ v, Measure (X v)) (χ : ∀ v, X v → ℂ)
    (L : ℕ → ℝ) (n : ℕ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ v in atTop, ∀ j P,
    (fieldRow (F j) hcov).degree v P = 1 →
    BranchLifts (μ v) (C v (some ⟨j,P⟩)) (χ v) (placeNorm V v) (L v) n
      (branchPhase hcov (t j) v P) (D * placeNorm V v ^ (n - 1) * Real.sqrt (placeNorm V v)⁻¹)

variable {L : ℕ → ℝ} {n : ℕ}

omit [Fintype I] [DecidableEq I] in
theorem branchSums_of_reductionFibers (ht : ∀ j, TwistBounds (t j))
    (hi : ∀ v, Integrable (χ v) (μ v)) (hr : ReductionFibers F hcov t C μ χ L n) :
    BranchSums F hcov t C μ χ (fun v => L v) n := by
  obtain ⟨D,hD,h⟩ := hr
  refine ⟨D,hD,?_⟩
  filter_upwards [h] with v hv
  intro j P hP
  have hq := zero_lt_one.trans (one_lt_placeNorm V v)
  exact phase_integral_of_branchLifts (hi v) (norm_branchPhase_le hcov (ht j) v P)
    (mul_nonneg (mul_nonneg hD (pow_nonneg hq.le _)) (Real.sqrt_nonneg _)) (hv j P hP)

/-- The order formulas, exceptional cover and reduction fibers remain
geometric inputs. Only coordinates with a boundary require positive dimension. -/
theorem localEstimates_of_goodReduction (hV : Function.Injective V)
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
    LocalEstimate (placeNorm V) (1 / 2) (fun j => twistRow hcov (t j)) μ u χ := by
  obtain ⟨href,hL⟩ := estimate_of_orderFormulas (tendsto_inv_placeNorm hV) ho
  have ha := estimate_of_exceptionalCover (fun v => zero_lt_one.trans (one_lt_placeNorm V v)) he
  exact ⟨href,localEstimate_of_branchSums F hcov t C ht hu hi hn hc hd hw h₁ hempty href ha
    hdim hL (branchSums_of_reductionFibers F hcov t C ht hi hr)⟩

end Manin
