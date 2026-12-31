import Manin.BigPacking
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.Compactness.Compact

/-! Theorem 10.1. A compact set in the adelic base enlarged by a
compact set of inverse translations captures only finitely many
rational base points. Apply this before using volume tightness. -/
namespace Manin
open MeasureTheory Set Filter

variable {G X Z Y : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace Z]
    (i : X → G) (q : X → Y) (j : Y → Z) (π : G → Z)
    (r : Z → G → Z) (hr : Continuous (Function.uncurry r))
    (he : ∀ x k, r (π (i x * k)) k = j (q x))
    (hj : ∀ C : Set Z, IsCompact C → (j ⁻¹' C).Finite)
    (Ω : Set G) (hk : IsCompact (closure Ω))

def bigPackingTranslate (i : X → G) (Ω : Set G) (x : X) : Set G :=
  (fun z => (i x)⁻¹ * z) ⁻¹' Ω

include hr he hj hk in
theorem big_escape (C : Set Z) (hc : IsCompact C) :
    ∃ s : Finset Y, ∀ x, q x ∉ s → ∀ z ∈ bigPackingTranslate i Ω x, π z ∉ C := by
  let D := (Function.uncurry r) '' (C ×ˢ closure Ω)
  have hf := hj D ((hc.prod hk).image hr)
  refine ⟨hf.toFinset,fun x hx z hz hC => hx (hf.mem_toFinset.mpr ?_)⟩
  refine ⟨(π z,(i x)⁻¹ * z),⟨hC,subset_closure hz⟩,?_⟩
  simpa only [mul_inv_cancel_left] using he x ((i x)⁻¹ * z)

variable [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant]

omit [TopologicalSpace G] in
theorem big_translate_mass (x : X) :
    μ (bigPackingTranslate i Ω x) = μ Ω :=
  measure_preimage_mul μ (i x)⁻¹ Ω

variable [DecidableEq Y] {ι : Type*} {l : Filter ι} (A : ι → Finset X) (d : ι → ℝ)
    (V : ι → Set G)
    (hv : ∀ᶠ b in l, μ (V b) ≠ ⊤)
    (hd : ∀ᶠ b in l, 0 < d b)
    (ha : ∀ᶠ b in l, ∀ x ∈ A b, ∀ k ∈ Ω, i x * k ∈ V b)
    (ht : ∀ δ : ℝ, 0 < δ → ∃ C : Set Z, IsCompact C ∧
      ∀ᶠ b in l, μ.real (V b ∩ π ⁻¹' Cᶜ) / d b ≤ δ)

include hr he hj hk hv hd ha ht in
theorem big_escape_bound (hm : MeasurableSet Ω) (hf : μ Ω ≠ ⊤) (hp : 0 < μ.real Ω)
    (hdis : Pairwise fun x y => Disjoint (bigPackingTranslate i Ω x) (bigPackingTranslate i Ω y)) :
    ∀ ε : ℝ, 0 < ε → ∃ s : Finset Y, ∀ᶠ b in l,
      ((A b).filter fun x => q x ∉ s).card / d b ≤ ε := by
  let U := fun C : {C : Set Z // IsCompact C} => fun b => V b ∩ π ⁻¹' C.valᶜ
  refine big_count_truncate μ (bigPackingTranslate i Ω) (fun x => hm.preimage
    (measurable_const_mul (i x)⁻¹)) (fun x => (big_translate_mass i Ω μ x).trans_ne hf)
    hdis (fun x => congrArg ENNReal.toReal (big_translate_mass i Ω μ x)) A q d U hd hp ?_ ?_ ?_
  · intro C
    exact hv.mono fun b hb => (measure_mono inter_subset_left).trans_lt hb.lt_top |>.ne
  · intro δ hδ
    obtain ⟨C,hC,h⟩ := ht δ hδ
    exact ⟨⟨C,hC⟩,h⟩
  · intro C
    obtain ⟨s,hs⟩ := big_escape i q j π r hr he hj Ω hk C.val C.property
    refine ⟨s,?_⟩
    filter_upwards [ha] with b hb x hx hx' z hz
    refine ⟨?_,hs x hx' z hz⟩
    simpa only [mul_inv_cancel_left] using hb x hx ((i x)⁻¹ * z) hz

end Manin
