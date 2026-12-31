import Manin.PadicDiskRaw
import Manin.LocalDiskTransport

/-! Lemma 6.3. Forget the subtype tags in the transverse coordinates of
a centered disk. The normal coordinate remains unscaled. -/

namespace Manin
open MeasureTheory Set

noncomputable def padicTangentMap (p d : ℕ) [Fact p.Prime] :
    ↥((univ : Set (PadicTangents p d)) ×ˢ {z : ℤ_[p] | PadicInt.toZMod z = 0}) →
    ↥(localDiskDomain (PadicInt.toZMod : ℤ_[p] →+* ZMod p) d) :=
  fun q => ⟨((fun i => (q.val.1 i).val), q.val.2), fun i _ => (q.val.1 i).property,
    q.property.2⟩

variable {p : ℕ} [Fact p.Prime] [MeasurableSpace ℤ_[p]] [OpensMeasurableSpace ℤ_[p]]
    (σ : Measure ℤ_[p]) [IsProbabilityMeasure σ]

theorem padic_tangent_measure_map (d : ℕ) :
    (padicTangentMeasure σ d).map (fun y i => (y i : ℤ_[p])) =
      Measure.pi (fun _ : Fin (d - 1) => σ.restrict {x | PadicInt.toZMod x = 0}) := by
  have he : MeasurePreserving (Subtype.val : PadicZeroFiber p → ℤ_[p])
      (σ.comap Subtype.val) (σ.restrict {x | PadicInt.toZMod x = 0}) :=
    ⟨measurable_subtype_coe, map_comap_subtype_coe (padic_fiber_measurable _) σ⟩
  exact (measurePreserving_pi
    (fun _ : Fin (d - 1) => σ.comap (Subtype.val : PadicZeroFiber p → ℤ_[p]))
    (fun _ => σ.restrict {x | PadicInt.toZMod x = 0})
    (f := fun _ => Subtype.val) (fun _ => he)).map_eq

theorem padic_tangent_map (d : ℕ) :
    MeasurePreserving (padicTangentMap p d)
      (((padicTangentMeasure σ d).prod σ).comap
        (Subtype.val : ↥((univ : Set (PadicTangents p d)) ×ˢ
          {z : ℤ_[p] | PadicInt.toZMod z = 0}) → _))
      ((localDiskProduct σ d).comap
        (Subtype.val : ↥(localDiskDomain (PadicInt.toZMod : ℤ_[p] →+* ZMod p) d) → _)) := by
  let U := (univ : Set (PadicTangents p d)) ×ˢ {z : ℤ_[p] | PadicInt.toZMod z = 0}
  let D := localDiskDomain (PadicInt.toZMod : ℤ_[p] →+* ZMod p) d
  let f : PadicTangents p d → Fin (d - 1) → ℤ_[p] := fun y i => (y i).val
  have hf : Measurable f :=
    measurable_pi_iff.mpr fun i => measurable_subtype_coe.comp (measurable_pi_apply i)
  have hU : MeasurableSet U := MeasurableSet.univ.prod (padic_fiber_measurable _)
  have hD : MeasurableSet D :=
    (MeasurableSet.univ_pi fun _ => padic_fiber_measurable _).prod (padic_fiber_measurable _)
  have hT : Measurable (padicTangentMap p d) := by
    have h : Measurable ((Prod.map f (id : ℤ_[p] → ℤ_[p])) ∘ (Subtype.val : U → _)) :=
      (hf.prodMap measurable_id).comp measurable_subtype_coe
    exact h.subtype_mk (h := fun q => (padicTangentMap p d q).property)
  refine ⟨hT, ?_⟩
  have hi : Function.LeftInverse (Measure.comap (Subtype.val : D → _))
      (Measure.map (Subtype.val : D → _)) :=
    (MeasurableEmbedding.subtype_coe hD).comap_map
  apply hi.injective
  have hcomp : (Subtype.val : D → _) ∘ padicTangentMap p d =
      Prod.map f (id : ℤ_[p] → ℤ_[p]) ∘ (Subtype.val : U → _) := rfl
  haveI : IsFiniteMeasure (padicTangentMeasure σ d) := by
    unfold padicTangentMeasure
    infer_instance
  have hm : (padicTangentMeasure σ d).map f =
      Measure.pi (fun _ : Fin (d - 1) => σ.restrict {x | PadicInt.toZMod x = 0}) :=
    padic_tangent_measure_map σ d
  rw [Measure.map_map measurable_subtype_coe hT, hcomp, ← Measure.map_map
    (hf.prodMap measurable_id) measurable_subtype_coe, map_comap_subtype_coe hU,
    map_comap_subtype_coe hD]
  unfold U D localDiskProduct localDiskDomain
  rw [← Measure.prod_restrict, Measure.restrict_univ, ← Measure.map_prod_map
    _ _ hf measurable_id, Measure.map_id, hm, ← Measure.prod_restrict, Measure.restrict_pi_pi]

end Manin
