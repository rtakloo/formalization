import Manin.BorelRows
import Manin.IdealTwist

/-! §3, equation (3.5) on bounded Borel sets for the specified ideal
characters, with a singleton summation index for each omitted coordinate. -/

namespace Manin
open MeasureTheory Filter Topology Asymptotics IsDedekindDomain
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))}
    {V : ℕ → HeightOneSpectrum (𝓞 K)} {I : Type} [Fintype I] [DecidableEq I]
    (F : I → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    {ρ : I → ℝ} {X : ℕ → Type} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsFiniteMeasure (μ i)] {R : ∀ i, Set (X i)}
    {ε : ℝ} {u : ∀ i, X i → I → ℝ} {χ : ∀ i, X i → ℂ}

theorem borelExpansion_of_fields (hV : Function.Injective V)
    (hcov : ∀ w, w ∉ S ↔ ∃ n, V n = w)
    (hc : ∀ j, FieldCountInput (primeModulus (F j) S) (ρ j))
    (hp : ∀ i, μ i (R i) ≠ 0) (hR : ∀ i, MeasurableSet (R i)) (hε : 0 < ε)
    (ha : (fun i => (μ i).real (R i) - 1) =O[atTop] (fun i => placeNorm V i ^ (-(1 + ε))))
    (hu : ∀ i, Measurable (u i)) (hn : ∀ i x, 0 ≤ u i x)
    (h0 : ∀ i, ∀ x ∈ R i, u i x = 0)
    (he₀ : LocalEstimate (placeNorm V) ε (fun j => fieldRow (F j) hcov) μ u (fun _ _ => 1))
    (hm : ∀ i, Measurable (χ i)) (hχ : ∀ i x, ‖χ i x‖ = 1)
    (h1 : ∀ i, ∀ x ∈ R i, χ i x = 1)
    (t : ∀ j, IdealTwist (primeModulus (F j) S)) (ht : ∀ j, TwistBounds (t j))
    (he : LocalEstimate (placeNorm V) ε (fun j => twistRow hcov (t j)) μ u χ) :
    let r := fun j => twistRow hcov (t j)
    BorelExpansion (restrictedMeasure hp hR (summable_prime_reference_errors hV hε ha))
      (fun y => ∑' i, u i (y.val i)) (fun y => ∏' i, χ i (y.val i))
      (fun (x : ∀ j, twistIndex (t j)) j => twistLog (t j) (x j))
      (fun x => ∏ j, twistWeight (t j) (x j))
      (fun v => boxOperator (hu v) (integrable_unit_phase (μ := μ) hm hχ v) *
        localTheta (fun i => atomShift (atPlace (rowShift (placeNorm V) r) v i)
          (atPlace (fun j => rowWeight (placeNorm V) (r j)) v i))
          (placeCount (fun j => (r j).primes) v)) := by
  exact borelExpansion_of_rows hV hp hR hε ha hu hn h0
    (fun j => validRow_field (F j) hV hcov (hc j)) he₀ hm hχ h1
    (fun j => rowBounds_twist hcov (ht j)) he
    (fun j => rowExpansion_twist hV hcov (hc j) (ht j))

end Manin
