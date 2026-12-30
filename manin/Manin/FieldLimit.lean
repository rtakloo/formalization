import Manin.FieldCounts
import Manin.RowVolumes
import Manin.UnorderedMass
import Manin.NormalizedCoefficients

/-! §3, Lemma 3.3, main term. All ideal characters in the first-contact
terms are trivial. The phases on the local measure spaces remain arbitrary
unit phases subject to the indicated local estimates. -/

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
    (hc : ∀ j, FieldCountInput (primeModulus (F j) S) (ρ j))
    (hp : ∀ i, μ i (R i) ≠ 0) (hR : ∀ i, MeasurableSet (R i)) (hε : 0 < ε)
    (ha : (fun i => (μ i).real (R i) - 1) =O[atTop] (fun i => placeNorm V i ^ (-(1 + ε))))
    (hu : ∀ i, Measurable (u i)) (hn : ∀ i x, 0 ≤ u i x)
    (h0 : ∀ i, ∀ x ∈ R i, u i x = 0) (hv : ∀ s, Measurable (v s))
    (he₀ : LocalEstimate (placeNorm V) ε (fun j => fieldRow (F j) hcov) μ u (fun _ _ => 1))

include hc hu hn h0 hv he₀

/-- The ball volume bound uses just the untwisted local estimate. -/
theorem volumeBoxBound_of_fields :
    VolumeBoxBound
      ((restrictedMeasure hp hR (summable_prime_reference_errors hV hε ha)).prod (Measure.pi ν))
      (fun y => (∑' i, u i (y.1.val i)) + ∑ s, v s (y.2 s)) :=
  volumeBoxBound_of_rows hV hp hR hε ha hu hn h0 hv
    (fun j => validRow_field (F j) hV hcov (hc j)) he₀

/-- The normalized factors have an unordered product over the exceptional
finite places, archimedean places and remaining places. This very product
occurs in the translated integral limit. -/
theorem twisted_volume_of_fields
    (hm : ∀ i, Measurable (χ i)) (hχ : ∀ i x, ‖χ i x‖ = 1)
    (h1 : ∀ i, ∀ x ∈ R i, χ i x = 1)
    (hw : ∀ s, Measurable (fun x => φ s x * ξ s x))
    (hξ : ∀ s x, ‖ξ s x‖ = 1) (hφ : ∀ s x, ‖φ s x‖ ≤ C s)
    (he : LocalEstimate (placeNorm V) ε (fun j => fieldRow (F j) hcov) μ u χ) :
    let g := fun s => ∫ x, φ s x * ξ s x ∂ν s
    let f := fun i => ∫ x, χ i x ∂μ i
    HasProd (normalizedFactor (V := V) F g f) (∏' s, normalizedFactor (V := V) F g f s) ∧
    ∀ ψ : (I → ℝ) → ℂ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun t => ∫ y : ↥(restrictedSpace R) × (∀ s, Z s),
        (∏' i, χ i (y.1.val i)) * (∏ s, φ s (y.2 s) * ξ s (y.2 s)) *
          ψ ((∑' i, u i (y.1.val i)) + (∑ s, v s (y.2 s)) - t)
          ∂(restrictedMeasure hp hR (summable_prime_reference_errors hV hε ha)).prod (Measure.pi ν))
        atTop (𝓝 ((∏ j, (ρ j : ℂ)) * (∏' s, normalizedFactor (V := V) F g f s) * ∫ x, ψ x)) := by
  intro g f
  have hr := fun j => validRow_field (F j) hV hcov (hc j)
  obtain ⟨b, hb, hl⟩ := twisted_volume_of_rows (ν := ν) hV hp hR hε ha hu hn h0 hv
    hr he₀ hm hχ h1 hw hξ hφ hr he
  have hcontact := contactSeries_of_localEstimate (fun i => (one_lt_placeNorm V i).le)
    hr hu (integrable_unit_phase hm hχ) he
  have hb' : HasProd (fun i => f i * rowCorrection (placeNorm V)
      (fun j => fieldRow (F j) hcov) i) b := by
    have hm' := hasProd_mass_of_contacts
      (fun i => (rationalPrimeBelow_prime (V i)).two_le)
      (fun i => rationalPrimeBelow_le_absNorm (V i)) (primeFiber_encard_le_finrank hV)
      hε hcontact (b := b) (by simpa only [boxOperator_mass] using hb)
    simpa only [boxOperator_mass] using hm'
  refine ⟨(hasProd_normalizedFactor F hcov g f hb').multipliable.hasProd, fun ψ hψ hk => ?_⟩
  rw [← normalized_main_term F hcov g f ρ hb' (∫ x, ψ x)]
  exact hl ψ hψ hk

end Manin
