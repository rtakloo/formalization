import Manin.FieldLimit
import Manin.VolumeTransport
import Manin.ArtinFactors

/-! Proposition 3.1. Transfer the unramified product test from the restricted
product in Lemma 3.3 to the adelic space and insert the Artin factors. -/

namespace Manin

open MeasureTheory Filter Topology Asymptotics IsDedekindDomain
open scoped NumberField NNReal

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

/-- For unramified boundary characters, transport both the uniform bound
and the test limit. The scalar b is specified by a product of local integrals.
Convergence of this product is a conclusion, including when a factor vanishes. -/
theorem unramified_volume_of_fields
    (hm : ∀ i, Measurable (χ i)) (hχ : ∀ i x, ‖χ i x‖ = 1)
    (h1 : ∀ i, ∀ x ∈ R i, χ i x = 1)
    (hw : ∀ s, Measurable (fun x => φ s x * ξ s x))
    (hξ : ∀ s x, ‖ξ s x‖ = 1) (hφ : ∀ s x, ‖φ s x‖ ≤ C s)
    (he : LocalEstimate (placeNorm V) ε (fun j => fieldRow (F j) hcov) μ u χ)
    {Y : Type*} [MeasurableSpace Y] {νY : Measure Y} {uY : Y → I → ℝ} {f : Y → ℂ}
    {p : ↥(restrictedSpace R) × (∀ s, Z s) → Y} {c : ℝ≥0}
    (hπ : Measurable p)
    (hνY : νY = c • ((restrictedMeasure hp hR (summable_prime_reference_errors hV hε ha)).prod
      (Measure.pi ν)).map p)
    (huY : Measurable uY)
    (hheight : uY ∘ p = fun y => (∑' i, u i (y.1.val i)) + ∑ s, v s (y.2 s))
    (hf : Measurable f)
    (hweight : f ∘ p = fun y =>
      (∏' i, χ i (y.1.val i)) * ∏ s, φ s (y.2 s) * ξ s (y.2 s))
    {Ω : Type*} (e : ((↥S ⊕ T) ⊕ ℕ) ≃ Ω) {lU lX raw w : Ω → ℂ}
    (hX : ∀ s, lX (e s) = lU (e s) * boundaryZeta (V := V) F s)
    (hraw : ∀ s, Sum.elim (fun j => ∫ x, φ j x * ξ j x ∂ν j) (fun i => ∫ x, χ i x ∂μ i) s =
      (lU (e s))⁻¹ * raw (e s))
    (hlocal : ∀ v, w v = (lX v)⁻¹ * raw v)
    {pX : ℝ} {b : ℂ} (hpX : pX = (c : ℝ) * ∏ j, ρ j)
    (hb : b = (pX : ℂ) * ∏' v, w v) :
    VolumeBoxBound νY uY ∧ HasProd w (∏' v, w v) ∧
    ∀ ψ : (I → ℝ) → ℂ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun t => ∫ y, f y * ψ (uY y - t) ∂νY) atTop (𝓝 (b * ∫ x, ψ x)) := by
  have hbox := volumeBoxBound_of_fields (ν := ν) F hV hcov hc hp hR hε ha hu hn h0 hv he₀
  obtain ⟨hprod, ht⟩ := twisted_volume_of_fields (ν := ν) F hV hcov hc hp hR hε ha
    hu hn h0 hv he₀ hm hχ h1 hw hξ hφ he
  have heq := normalizedFactor_eq_artin F e hX hraw hlocal
  refine ⟨volumeBoxBound_transport hπ hνY huY hheight hbox,
    hasProd_artin_factors F e heq hprod, fun ψ hψ hk => ?_⟩
  have ht' := tendsto_volume_transport hπ hνY huY hheight hf hweight hψ (ht ψ hψ hk)
  rw [hb, ← artin_main_term F e hpX heq]
  exact ht'

end Manin
