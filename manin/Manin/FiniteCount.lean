import Manin.FiniteVolume
import Manin.NarrowCounts
import Manin.FieldCounts

/-! §3, Lemma 3.3. Supply the unweighted count independently in each
field, with the elementary normalization in degree one. -/
namespace Manin
open MeasureTheory Filter Topology Asymptotics IsDedekindDomain
open scoped NumberField nonZeroDivisors

def OrdinaryClassInput {E : Type} [Field E] [NumberField E] (q : (Ideal (𝓞 E))⁰) : Prop :=
  2 ≤ Module.finrank ℚ E →
    ∃ α : ℝ, Tendsto (fullZetaScaled E) (𝓝[>] (1 : ℝ)) (𝓝 α) ∧ GRSEstimate q α

theorem finite_field_count_input {E : Type} [Field E] [NumberField E]
    {q : (Ideal (𝓞 E))⁰} (h : OrdinaryClassInput q) :
    FieldCountInput q (fullZetaResidue E) := by
  by_cases hd : Module.finrank ℚ E = 1
  · exact Or.inl ⟨hd,narrowOne_residue hd⟩
  · have hp : 0 < Module.finrank ℚ E := Module.finrank_pos
    have hn : 2 ≤ Module.finrank ℚ E := by omega
    obtain ⟨_,hz,hg⟩ := h hn
    exact narrow_field_input hn (grs_narrow_input hz (fun _ => hg))

variable {K : Type} [Field K] [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))}
    {V : ℕ → HeightOneSpectrum (𝓞 K)} {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T]
    (F : I → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    {X : ℕ → Type} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsFiniteMeasure (μ i)] {R : ∀ i, Set (X i)}
    {ε : ℝ} {u : ∀ i, X i → I → ℝ} {χ : ∀ i, X i → ℂ}
    {Z : (↥S ⊕ T) → Type*} [∀ s, MeasurableSpace (Z s)]
    {ν : ∀ s, Measure (Z s)} [∀ s, IsFiniteMeasure (ν s)]
    {v : ∀ s, Z s → I → ℝ} {φ ξ : ∀ s, Z s → ℂ} {C : (↥S ⊕ T) → ℝ}
    (hV : Function.Injective V) (hcov : ∀ w, w ∉ S ↔ ∃ n, V n = w)
    (hg : ∀ j, OrdinaryClassInput (primeModulus (F j) S))
    (hp : ∀ i, μ i (R i) ≠ 0) (hR : ∀ i, MeasurableSet (R i)) (hε : 0 < ε)
    (ha : (fun i => (μ i).real (R i) - 1) =O[atTop] (fun i => placeNorm V i ^ (-(1 + ε))))
    (hu : ∀ i, Measurable (u i)) (hn : ∀ i x, 0 ≤ u i x)
    (h0 : ∀ i, ∀ x ∈ R i, u i x = 0) (hv : ∀ s, Measurable (v s))
    (he₀ : LocalEstimate (placeNorm V) ε (fun j => fieldRow (F j) hcov) μ u (fun _ _ => 1))

include hg hu hn h0 hv he₀

/-- For the unweighted count, GRS is used only at the base modulus
and only for fields of absolute degree at least two. The character
hypotheses remain those of the finite-order volume theorem. -/
theorem finite_volume_of_narrow_zero
    (hm : ∀ i, Measurable (χ i)) (hχ : ∀ i x, ‖χ i x‖ = 1)
    (h1 : ∀ i, ∀ x ∈ R i, χ i x = 1)
    (hw : ∀ s, Measurable (fun x => φ s x * ξ s x))
    (hξ : ∀ s x, ‖ξ s x‖ = 1) (hφ : ∀ s x, ‖φ s x‖ ≤ C s)
    (t : ∀ j, IdealTwist (primeModulus (F j) S)) (ht : ∀ j, FiniteTwistInput S (t j))
    (hne : ∃ j, t j ≠ .trivial)
    (he : LocalEstimate (placeNorm V) ε (fun j => twistRow hcov (t j)) μ u χ) :
    ∀ ψ : (I → ℝ) → ℂ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun w => ∫ y : ↥(restrictedSpace R) × (∀ s, Z s),
        (∏' i, χ i (y.1.val i)) * (∏ s, φ s (y.2 s) * ξ s (y.2 s)) *
          ψ ((∑' i, u i (y.1.val i)) + (∑ s, v s (y.2 s)) - w)
          ∂(restrictedMeasure hp hR (summable_prime_reference_errors hV hε ha)).prod (Measure.pi ν))
        atTop (𝓝 0) := by
  exact finite_volume_of_fields_zero (ν := ν) (ρ := fun j => fullZetaResidue (F j))
    F hV hcov (fun j => finite_field_count_input (hg j))
    hp hR hε ha hu hn h0 hv he₀ hm hχ h1 hw hξ hφ t ht hne he

end Manin
