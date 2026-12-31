import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Comap

/-! Lemma 6.3. The integral comparison on the proper fiber descends
to the group by restricting along a measurable embedding. -/
namespace Manin
open MeasureTheory Set

variable {D G X : Type*} [MeasurableSpace D] [MeasurableSpace G] [MeasurableSpace X]
    {U S : Set D} {V : Set X} {j : G → X}
    {σ : Measure D} {ν : Measure G} {μ : Measure X}

theorem restrict_disk_comap (hs : S ⊆ U) (hU : MeasurableSet U) (hS : MeasurableSet S)
    {W : Set X} (hW : MeasurableSet W)
    {f : ↥U → X} (hf : Measurable f) (h : ∀ q : U, f q ∈ W ↔ q.val ∈ S) :
    (σ.comap (Subtype.val : ↥S → D)).map (f ∘ inclusion hs) =
    ((σ.comap (Subtype.val : ↥U → D)).map f).restrict W := by
  have hi : Measurable (inclusion hs) :=
    measurable_subtype_coe.subtype_mk (h := fun q : S => hs q.property)
  ext t ht
  rw [Measure.map_apply (hf.comp hi) ht,Measure.restrict_apply ht,
    Measure.map_apply hf (ht.inter hW),comap_subtype_coe_apply hS,comap_subtype_coe_apply hU]
  apply congrArg σ
  ext x
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨inclusion hs q,⟨hq,(h _).mpr q.property⟩,rfl⟩
  · rintro ⟨q,⟨hq,hw⟩,rfl⟩
    exact ⟨⟨q.val,(h q).mp hw⟩,hq,rfl⟩

theorem puncture_measure (hj : MeasurableEmbedding j) (hV : MeasurableSet V)
    (hs : S ⊆ U) (hU : MeasurableSet U) (hS : MeasurableSet S)
    (f : ↥U → X) (l : ↥S → G) (hf : Measurable f) (hl : Measurable l)
    (h : ∀ q : U, f q ∈ range j ↔ q.val ∈ S) (he : ∀ q, j (l q) = f (inclusion hs q))
    (hm : ν.map j = μ.restrict (range j))
    (hc : (σ.comap (Subtype.val : ↥U → D)).map f = μ.restrict V) :
    (σ.comap (Subtype.val : ↥S → D)).map l = ν.restrict (j ⁻¹' V) := by
  have H : ((σ.comap (Subtype.val : ↥S → D)).map l).map j =
      (ν.restrict (j ⁻¹' V)).map j := by
    have e : j ∘ l = f ∘ inclusion hs := funext he
    rw [Measure.map_map hj.measurable hl,e,restrict_disk_comap hs hU hS hj.measurableSet_range hf h,
      hc,← Measure.restrict_map hj.measurable hV,hm,Measure.restrict_comm hj.measurableSet_range]
  ext t ht
  have ht' := hj.measurableSet_image.mpr ht
  have E := congrArg (fun m : Measure X => m (j '' t)) H
  simpa only [Measure.map_apply hj.measurable ht',Set.preimage_image_eq _ hj.injective] using E

end Manin
