import Manin.FieldVanishing
import Manin.VolumeTransport

/-! §3, Proposition 3.1, ramified case. The kernel description of purity
detects a nontrivial or omitted row. The local estimates then give
vanishing on the model and on the target of the measure transport. -/

namespace Manin

open MeasureTheory Filter Topology Asymptotics IsDedekindDomain
open scoped NumberField NNReal

/-- A class outside the residue kernel has a nontrivial tag in some coordinate. -/
theorem exists_nontrivial_tag_of_purity {I A : Type*} [AddCommGroup A]
    {G : I → Type*} [∀ j, AddCommGroup (G j)] {B : AddSubgroup A}
    {d : A →+ (∀ j, G j)} {α : A} {Tag : I → Type*} (t e : ∀ j, Tag j)
    (hker : ∀ x, x ∈ B ↔ d x = 0) (ht : ∀ j, t j = e j ↔ d α j = 0)
    (hα : α ∉ B) : ∃ j, t j ≠ e j := by
  by_contra! h
  exact hα ((hker α).mpr (funext fun j => (ht j).mp (h j)))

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
    (hm : ∀ i, Measurable (χ i)) (hχ : ∀ i x, ‖χ i x‖ = 1)
    (h1 : ∀ i, ∀ x ∈ R i, χ i x = 1)
    (hw : ∀ s, Measurable (fun x => φ s x * ξ s x))
    (hξ : ∀ s x, ‖ξ s x‖ = 1) (hφ : ∀ s x, ‖φ s x‖ ≤ C s)
    (t : ∀ j, IdealTwist (primeModulus (F j) S)) (ht : ∀ j, TwistInput (t j))
    (hta : SimplePoleTauberian)
    (he : LocalEstimate (placeNorm V) ε (fun j => twistRow hcov (t j)) μ u χ)
    {Y : Type*} [MeasurableSpace Y] {νY : Measure Y} {c : ℝ≥0}
    {p : ↥(restrictedSpace R) × (∀ s, Z s) → Y}
    {uY : Y → I → ℝ} {f : Y → ℂ}
    (hpY : Measurable p)
    (hνY : νY = c • ((restrictedMeasure hp hR (summable_prime_reference_errors hV hε ha)).prod
      (Measure.pi ν)).map p)
    (huY : Measurable uY)
    (hu' : uY ∘ p = fun y => (∑' i, u i (y.1.val i)) + (∑ s, v s (y.2 s)))
    (hf : Measurable f)
    (hf' : f ∘ p = fun y =>
      (∏' i, χ i (y.1.val i)) * (∏ s, φ s (y.2 s) * ξ s (y.2 s)))

include hc hu hn h0 hv he₀ hm hχ h1 hw hξ hφ ht hta he hpY hνY huY hu' hf hf'

/-- Push the vanishing limit from the restricted product to the target. -/
theorem tendsto_field_zero_transport (hne : ∃ j, t j ≠ .trivial) :
    ∀ ψ : (I → ℝ) → ℂ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun w => ∫ y, f y * ψ (uY y - w) ∂νY) atTop (𝓝 0) := by
  intro ψ hψ hk
  have hl := twisted_volume_of_fields_zero (ν := ν) F hV hcov hc hp hR hε ha hu hn h0 hv
    he₀ hm hχ h1 hw hξ hφ t ht hne hta he ψ hψ hk
  simpa only [mul_zero] using tendsto_volume_transport hpY hνY huY hu' hf hf' hψ hl

/-- Purity is supplied as a kernel equality, together with the compatibility
of the local tags with the residues of the given class. -/
theorem tendsto_field_zero_of_purity {A : Type*} [AddCommGroup A]
    {G : I → Type*} [∀ j, AddCommGroup (G j)] {B : AddSubgroup A}
    {d : A →+ (∀ j, G j)} {α : A}
    (hker : ∀ x, x ∈ B ↔ d x = 0) (htag : ∀ j, t j = .trivial ↔ d α j = 0)
    (hα : α ∉ B) :
    ∀ ψ : (I → ℝ) → ℂ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun w => ∫ y, f y * ψ (uY y - w) ∂νY) atTop (𝓝 0) := by
  have hne := exists_nontrivial_tag_of_purity t (fun _ => .trivial) hker htag hα
  exact tendsto_field_zero_transport F hV hcov hc hp hR hε ha hu hn h0 hv he₀ hm hχ h1
    hw hξ hφ t ht hta he hpY hνY huY hu' hf hf' hne

end Manin
