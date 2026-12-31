import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! A22. Compare a measure transported onto an open subgroup with the
restriction of an ambient invariant measure. Uniqueness is applied on
the source, so the ambient group need not be second countable. -/

namespace Manin

open MeasureTheory
open scoped ENNReal

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [MeasurableSpace X] [BorelSpace X]
    (H : Subgroup G) (ho : IsOpen (H : Set G)) (e : X ≃ₜ* H) (μ : Measure G)

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup X] [MeasurableSpace X] [BorelSpace X] in
private theorem unitary_range :
    Set.range (fun x => (e x).val) = (H : Set G) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact (e x).property
  · intro hy
    obtain ⟨x, hx⟩ := e.surjective ⟨y, hy⟩
    exact ⟨x, congrArg Subtype.val hx⟩

omit [IsTopologicalGroup G] [IsTopologicalGroup X] in
include ho e in
theorem unitary_restrict_sigmaFinite [SigmaCompactSpace X] [IsFiniteMeasureOnCompacts μ] :
    SigmaFinite (μ.restrict (H : Set G)) := by
  let f : X → G := fun x => (e x).val
  have hf : MeasurableEmbedding f :=
    (ho.isOpenEmbedding_subtypeVal.comp e.toHomeomorph.isOpenEmbedding).measurableEmbedding
  have hc : Continuous f := continuous_subtype_val.comp e.toHomeomorph.continuous
  haveI : IsFiniteMeasureOnCompacts (μ.comap f) := by
    constructor
    intro A hA
    rw [hf.comap_apply]
    exact (hA.image hc).measure_lt_top
  have hr : Set.range f = (H : Set G) := unitary_range H e
  rw [← hr, ← hf.map_comap]
  exact hf.sigmaFinite_map

include ho in
theorem unitary_compare_haar [MeasurableMul₂ X] [μ.IsMulLeftInvariant]
    [SigmaFinite (μ.restrict (H : Set G))]
    (ν : Measure X) [ν.IsMulLeftInvariant] [SigmaFinite ν]
    (B : Set G) (hB : B ⊆ H) (h0 : μ B ≠ 0) (hf : μ B ≠ ∞)
    (he : ν ((fun x => (e x).val) ⁻¹' B) = μ B) :
    Measure.map (fun x => (e x).val) ν = μ.restrict (H : Set G) := by
  let f : X → G := fun x => (e x).val
  have hme : MeasurableEmbedding f :=
    (ho.isOpenEmbedding_subtypeVal.comp e.toHomeomorph.isOpenEmbedding).measurableEmbedding
  have hr : Set.range f = (H : Set G) := unitary_range H e
  have hmap : (μ.comap f).map f = μ.restrict (H : Set G) := by rw [hme.map_comap, hr]
  haveI : SigmaFinite (μ.comap f) :=
    SigmaFinite.of_map _ hme.measurable.aemeasurable (by rw [hmap]; infer_instance)
  have hm (x y : X) : f (x * y) = f x * f y := by
    unfold f
    rw [map_mul]
    rfl
  haveI : (μ.comap f).IsMulLeftInvariant := by
    apply (forall_measure_preimage_mul_iff _).mp
    intro g A _
    have hset : f '' ((fun y => g * y) ⁻¹' A) = (fun y => f g * y) ⁻¹' (f '' A) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨g * x, hx, hm g x⟩
      · rintro ⟨x, hx, hxy⟩
        refine ⟨g⁻¹ * x, ?_, ?_⟩
        · change g * (g⁻¹ * x) ∈ A
          rwa [mul_inv_cancel_left]
        · apply mul_left_cancel (a := f g)
          rw [← hm, mul_inv_cancel_left]
          exact hxy
    rw [hme.comap_apply, hme.comap_apply, hset, measure_preimage_mul]
  have hb : μ.comap f (f ⁻¹' B) = μ B := by
    rw [hme.comap_apply, Set.image_preimage_eq_inter_range, hr, Set.inter_eq_self_of_subset_left hB]
  have hν : ν = μ.comap f := by
    have h := measure_eq_div_smul ν (μ.comap f) (s := f ⁻¹' B)
      (hb.trans_ne h0) (hb.trans_ne hf)
    change ν (f ⁻¹' B) = μ B at he
    rw [hb, he, ENNReal.div_self h0 hf, one_smul] at h
    exact h
  rw [hν]
  exact hmap

end Manin
