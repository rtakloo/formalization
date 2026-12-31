import Mathlib.Topology.Homeomorph.Lemmas

/-! Lemma 6.3. Pull the chart of a proper fiber back to the group
along its embedding. The group cuts out exactly the punctured disk. -/
namespace Manin
open Set Topology
variable {D G X : Type*} [TopologicalSpace D] [TopologicalSpace G] [TopologicalSpace X]

theorem homeo_of_same_image {f : D → X} {g : G → X} (hf : IsEmbedding f)
    (hg : IsEmbedding g) (h : range f = range g) :
    ∃ L : D ≃ₜ G, ∀ q, g (L q) = f q := by
  refine ⟨hf.toHomeomorph.trans ((Homeomorph.setCongr h).trans hg.toHomeomorph.symm),?_⟩
  intro q
  exact congrArg Subtype.val
    (hg.toHomeomorph.apply_symm_apply ((Homeomorph.setCongr h) (hf.toHomeomorph q)))

theorem puncture_homeo {U S : Set D} {V : Set X} {j : G → X} (hj : IsEmbedding j)
    (E : ↥U ≃ₜ ↥V) (hs : S ⊆ U) (h : ∀ q : U, (E q).val ∈ range j ↔ q.val ∈ S) :
    ∃ L : ↥S ≃ₜ ↥(j ⁻¹' V), ∀ q, j (L q).val = (E (inclusion hs q)).val := by
  let f : ↥S → X := fun q => (E (inclusion hs q)).val
  let g : ↥(j ⁻¹' V) → X := fun y => j y.val
  have hf : IsEmbedding f :=
    IsEmbedding.subtypeVal.comp (E.isEmbedding.comp (IsEmbedding.inclusion hs))
  have hg : IsEmbedding g := hj.comp IsEmbedding.subtypeVal
  refine homeo_of_same_image hf hg ?_
  ext x
  constructor
  · rintro ⟨q,rfl⟩
    obtain ⟨y,hy⟩ := (h (inclusion hs q)).mpr q.property
    have hv : j y ∈ V := hy.symm ▸ (E (inclusion hs q)).property
    exact ⟨⟨y,hv⟩,hy⟩
  · rintro ⟨y,rfl⟩
    let t : ↥V := ⟨j y.val,y.property⟩
    have he : (E (E.symm t)).val = j y.val := congrArg Subtype.val (E.apply_symm_apply t)
    have hq := (h (E.symm t)).mp ⟨y.val,he.symm⟩
    exact ⟨⟨(E.symm t).val,hq⟩,he⟩

end Manin
