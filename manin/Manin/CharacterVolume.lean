import Manin.CommonRows
import Manin.FieldVanishing

/-! Lemma 8.3. A nontrivial boundary character forces a zero
product-test limit on the constructed restricted product. Use the
ordinary pole for the untwisted row in every degree. -/

namespace Manin

open MeasureTheory Filter Topology Asymptotics IsDedekindDomain
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))}
    {V : ℕ → HeightOneSpectrum (𝓞 K)} {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T]
    (F : I → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    {ρ : I → ℝ}
    {X : ℕ → Type} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsFiniteMeasure (μ i)] {R : ∀ i, Set (X i)}
    {ε : ℝ} {u : ∀ i, X i → I → ℝ} {χ : ∀ i, X i → ℂ}
    {Z : (↥S ⊕ T) → Type*} [∀ s, MeasurableSpace (Z s)]
    {ν : ∀ s, Measure (Z s)} [∀ s, IsFiniteMeasure (ν s)]
    {v : ∀ s, Z s → I → ℝ} {φ ξ : ∀ s, Z s → ℂ} {C : (↥S ⊕ T) → ℝ}
    (hV : Function.Injective V) (hcov : ∀ w, w ∉ S ↔ ∃ n, V n = w)
    (hc : ∀ j, OrdinaryZetaPole (F j) (ρ j))
    (hp : ∀ i, μ i (R i) ≠ 0) (hR : ∀ i, MeasurableSet (R i)) (hε : 0 < ε)
    (ha : (fun i => (μ i).real (R i) - 1) =O[atTop] (fun i => placeNorm V i ^ (-(1 + ε))))
    (hu : ∀ i, Measurable (u i)) (hn : ∀ i x, 0 ≤ u i x)
    (h0 : ∀ i, ∀ x ∈ R i, u i x = 0) (hv : ∀ s, Measurable (v s))
    (he₀ : LocalEstimate (placeNorm V) ε (fun j => fieldRow (F j) hcov) μ u (fun _ _ => 1))

include hc hu hn h0 hv he₀

/-- Local phases on points need not agree with the ideal characters.
Their relationship is expressed by the twisted local estimate. -/
theorem character_volume_zero
    (hm : ∀ i, Measurable (χ i)) (hχ : ∀ i x, ‖χ i x‖ = 1)
    (h1 : ∀ i, ∀ x ∈ R i, χ i x = 1)
    (hw : ∀ s, Measurable (fun x => φ s x * ξ s x))
    (hξ : ∀ s x, ‖ξ s x‖ = 1) (hφ : ∀ s x, ‖φ s x‖ ≤ C s)
    (η : ∀ j, NarrowIdele (F j) →* ℂ)
    (hη : ∀ j, Continuous (η j)) (hnorm : ∀ j x, ‖η j x‖ = 1)
    (hd : ∀ j x, η j (narrowDiagonal (F j) x) = 1)
    (harch : ∀ j a, η j (unitaryArch (F j) a) = 1)
    (hun : ∀ j, NarrowUnramified (primeModulus (F j) S) (η j))
    (hap : ∀ j, η j ≠ 1 → ArchClassification (F j) ∧ UnitaryMellin ∧
      UnitaryContinuation (F j) ∧ UnitaryFactorization (F j))
    (hne : ∃ j, η j ≠ 1) (hta : SimplePoleTauberian)
    (he : LocalEstimate (placeNorm V) ε (fun j => twistRow hcov
      (characterTwist (primeModulus (F j) S) (η j))) μ u χ) :
    ∀ ψ : (I → ℝ) → ℂ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun w => ∫ y : ↥(restrictedSpace R) × (∀ s, Z s),
        (∏' i, χ i (y.1.val i)) * (∏ s, φ s (y.2 s) * ξ s (y.2 s)) *
          ψ ((∑' i, u i (y.1.val i)) + (∑ s, v s (y.2 s)) - w)
          ∂(restrictedMeasure hp hR (summable_prime_reference_errors hV hε ha)).prod (Measure.pi ν))
        atTop (𝓝 0) := by
  let t := fun j => characterTwist (primeModulus (F j) S) (η j)
  have hr₀ := fun j => pole_ordinary_row hV hcov (hc j) hta
  have hr (j : I) : ValidRow (placeNorm V) (twistRow hcov (t j)) (twistMean (ρ j) (t j)) :=
    character_row hV hcov (hη j) (hnorm j) (hd j) (harch j) (hun j) (hc j) hta (hap j)
  obtain ⟨b, _, hl⟩ := twisted_volume_of_rows (ν := ν) hV hp hR hε ha hu hn h0 hv
    hr₀ he₀ hm hχ h1 hw hξ hφ hr he
  obtain ⟨j, hj⟩ := hne
  have hz : ∃ i, twistMean (ρ i) (t i) = 0 := ⟨j, twistMean_zero (t := t j) (fun h => hj ((characterTwist_trivial (χ := η j)).mp h)) (ρ j)⟩
  intro ψ hψ hk
  have h := hl ψ hψ hk
  rw [zero_residue_factors (c := fun i => twistMean (ρ i) (t i)) hz] at h
  exact h

end Manin
