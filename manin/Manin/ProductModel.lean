import Manin.PlaceData
import Manin.FieldTransport
import Manin.FieldZeroTransport

/-! §3, Proposition 3.1. A separate good-place presentation may be used
for each product test. Its normalized global measure, height and weight
are fixed before choosing the presentation. -/

namespace Manin
open MeasureTheory Filter Topology IsDedekindDomain
open scoped NumberField NNReal

variable {K : Type} [Field K] [NumberField K]
    {I : Type} [Fintype I] [DecidableEq I] (T : Type) [Fintype T]
    (F : I → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    {Y : Type*} [MeasurableSpace Y]
    {A : Type*} [AddCommGroup A] {G : I → Type*} [∀ j, AddCommGroup (G j)]
    {νY : Measure Y} {uY : Y → I → ℝ} {f : Y → ℂ} {b : ℂ}
    {d : A →+ (∀ j, G j)} {α : A} {B : AddSubgroup A}

omit [Fintype T] in
def ProductFactors {S : Finset (HeightOneSpectrum (𝓞 K))}
    (V : ℕ → HeightOneSpectrum (𝓞 K)) (c : ℝ≥0) (ρ : I → ℝ)
    (g : (↥S ⊕ T) → ℂ) (a : ℕ → ℂ) (b : ℂ) : Prop :=
  ∃ (Ω : Type) (e : ((↥S ⊕ T) ⊕ ℕ) ≃ Ω) (lU lX raw w : Ω → ℂ) (pX : ℝ),
    (∀ s, lX (e s) = lU (e s) * boundaryZeta (V := V) F s) ∧
    (∀ s, Sum.elim g a s = (lU (e s))⁻¹ * raw (e s)) ∧
    (∀ v, w v = (lX v)⁻¹ * raw v) ∧ pX = (c : ℝ) * ∏ j, ρ j ∧
    b = (pX : ℂ) * ∏' v, w v

/-- The model includes a measure equality on the open orbit. For an
unramified class the target boundary integral b must be identified with
the normalized local product. No translated limit is part of the model. -/
def ProductModel (d : A →+ (∀ j, G j)) (α : A)
    (νY : Measure Y) (uY : Y → I → ℝ) (f : Y → ℂ) (b : ℂ) : Prop :=
  ∃ (S : Finset (HeightOneSpectrum (𝓞 K))) (V : ℕ → HeightOneSpectrum (𝓞 K))
    (hV : Function.Injective V) (hcov : ∀ w, w ∉ S ↔ ∃ n, V n = w)
    (t : ∀ j, IdealTwist (primeModulus (F j) S)) (ρ : I → ℝ)
    (X : ℕ → Type) (_ : ∀ i, MeasurableSpace (X i)) (μ : ∀ i, Measure (X i))
    (_ : ∀ i, IsFiniteMeasure (μ i)) (R : ∀ i, Set (X i))
    (hp : ∀ i, μ i (R i) ≠ 0) (hR : ∀ i, MeasurableSet (R i))
    (u : ∀ i, X i → I → ℝ) (χ : ∀ i, X i → ℂ) (hg : PlaceData F hcov t μ R u χ)
    (Z : (↥S ⊕ T) → Type) (_ : ∀ s, MeasurableSpace (Z s)) (ν : ∀ s, Measure (Z s))
    (_ : ∀ s, IsFiniteMeasure (ν s)) (v : ∀ s, Z s → I → ℝ)
    (φ ξ : ∀ s, Z s → ℂ) (C : (↥S ⊕ T) → ℝ)
    (p : ↥(restrictedSpace R) × (∀ s, Z s) → Y) (c : ℝ≥0),
    (∀ j, FieldCountInput (primeModulus (F j) S) (ρ j)) ∧
    (∀ j, TwistInput (t j)) ∧ (∀ j, t j = .trivial ↔ d α j = 0) ∧
    (∀ i, Measurable (u i)) ∧ (∀ i x, 0 ≤ u i x) ∧
    (∀ i, Measurable (χ i)) ∧ (∀ i x, ‖χ i x‖ = 1) ∧ (∀ s, Measurable (v s)) ∧
    (∀ s, Measurable (fun x => φ s x * ξ s x)) ∧
    (∀ s x, ‖ξ s x‖ = 1) ∧ (∀ s x, ‖φ s x‖ ≤ C s) ∧ Measurable p ∧
    νY = c • ((restrictedMeasure hp hR (summable_of_placeData F hcov t hV hg)).prod
      (Measure.pi ν)).map p ∧
    uY ∘ p = (fun y => (∑' i, u i (y.1.val i)) + ∑ s, v s (y.2 s)) ∧
    f ∘ p = (fun y => (∏' i, χ i (y.1.val i)) * ∏ s, φ s (y.2 s) * ξ s (y.2 s)) ∧
    (d α = 0 → ProductFactors T F V c ρ (fun s => ∫ x, φ s x * ξ s x ∂ν s)
      (fun i => ∫ x, χ i x ∂μ i) b)

theorem volume_of_productModel (hker : ∀ x, x ∈ B ↔ d x = 0)
    (hta : α ∉ B → SimplePoleTauberian) (huY : Measurable uY) (hf : Measurable f)
    (h : ProductModel (K := K) T F d α νY uY f b) :
    VolumeBoxBound νY uY ∧
    ∀ ψ : (I → ℝ) → ℂ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun t => ∫ y, f y * ψ (uY y - t) ∂νY) atTop
        (𝓝 (B.carrier.indicator (fun _ => b) α * ∫ x, ψ x)) := by
  classical
  obtain ⟨S,V,hV,hcov,t,ρ,X,mX,μ,hμ,R,hp,hR,u,χ,hg,Z,mZ,ν,hν,v,φ,ξ,C,p,c,
    hc,ht,htag,hu,hn,hm,hχ,hv,hw,hξ,hφ,hπ,hνY,hheight,hweight,hfactors⟩ := h
  obtain ⟨h0,h1,ha,he₀,he⟩ := localInputs_of_placeData F hcov t hV
    (fun j => twistBounds_of_input (ht j)) hu hm hχ hg
  have hε : 0 < (1 / 2 : ℝ) := by norm_num
  by_cases hα : α ∈ B
  · have hd := (hker α).mp hα
    have htriv : t = fun _ => .trivial := funext fun j => (htag j).mpr (by rw [hd]; rfl)
    rw [htriv] at he
    obtain ⟨Ω,e,lU,lX,raw,w,pX,hX,hraw,hlocal,hpX,hb⟩ := hfactors hd
    obtain ⟨hbox,_,hl⟩ := unramified_volume_of_fields F hV hcov hc hp hR hε ha hu hn h0
      hv he₀ hm hχ h1 hw hξ hφ he hπ hνY huY hheight hf hweight e hX hraw hlocal hpX hb
    rw [Set.indicator_of_mem (show α ∈ B.carrier from hα)]
    exact ⟨hbox,hl⟩
  · have hb := volumeBoxBound_of_fields (ν := ν) F hV hcov hc hp hR hε ha hu hn h0 hv he₀
    refine ⟨volumeBoxBound_transport hπ hνY huY hheight hb,fun ψ hψ hk => ?_⟩
    rw [Set.indicator_of_not_mem (show α ∉ B.carrier from hα),zero_mul]
    exact tendsto_field_zero_of_purity F hV hcov hc hp hR hε ha hu hn h0 hv he₀ hm hχ h1
      hw hξ hφ t ht (hta hα) he hπ hνY huY hheight hf hweight hker htag hα ψ hψ hk

end Manin
