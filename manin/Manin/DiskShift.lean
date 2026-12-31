import Manin.LocalDiskTransport
import Manin.LocalHaar

/-! Lemma 6.2. Translation in the ambient additive group preserves
the intrinsic disk measure whenever it permutes the disk. -/
namespace Manin
open MeasureTheory Set

theorem disk_shift {D : Type*} [AddCommGroup D] [MeasurableSpace D] [MeasurableAdd D]
    (σ : Measure D) [σ.IsAddLeftInvariant] {U : Set D} (hU : MeasurableSet U)
    {T : U → U} (hT : Measurable T) (hsur : Function.Surjective T)
    {a : D} (hshift : ∀ q, (T q).val = a + q.val) :
    (σ.comap (Subtype.val : U → D)).map T = σ.comap Subtype.val := by
  ext s hs
  have he : Subtype.val '' (T ⁻¹' s) = (fun x => a + x) ⁻¹' (Subtype.val '' s) := by
    ext x
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨T q,hq,hshift q⟩
    · rintro ⟨y,hy,hyx⟩
      obtain ⟨q,rfl⟩ := hsur y
      exact ⟨q,hy,add_left_cancel ((hshift q).symm.trans hyx)⟩
  rw [Measure.map_apply hT hs, comap_subtype_coe_apply hU, comap_subtype_coe_apply hU,
    he, measure_preimage_add]

theorem disk_product_measurable_add (D E : Type*) [Add D] [Add E]
    [MeasurableSpace D] [MeasurableSpace E] [MeasurableAdd D] [MeasurableAdd E] :
    MeasurableAdd (D × E) :=
  ⟨fun c => (measurable_fst.const_add c.1).prodMk (measurable_snd.const_add c.2),
   fun c => (measurable_fst.add_const c.1).prodMk (measurable_snd.add_const c.2)⟩

variable {O k : Type*} [CommRing O] [TopologicalSpace O] [IsTopologicalRing O]
    [CompactSpace O] [T2Space O] [MeasurableSpace O] [BorelSpace O] [Field k]
    {r : O →+* k} {d : ℕ} {T : ↥(localDiskDomain r d) → ↥(localDiskDomain r d)}
    {a : (Fin (d - 1) → O) × O}

theorem local_disk_shift (h₀ : MeasurableSet {x | r x = 0}) (hT : Measurable T)
    (hsur : Function.Surjective T) (hshift : ∀ q, (T q).val = a + q.val) :
    ((localDiskProduct (localIntegerHaar O) d).comap
      (Subtype.val : ↥(localDiskDomain r d) → _)).map T =
      (localDiskProduct (localIntegerHaar O) d).comap Subtype.val := by
  haveI := disk_product_measurable_add (Fin (d - 1) → O) O
  haveI := local_integer_haar (O := O)
  haveI := local_integer_probability (O := O)
  have hU : MeasurableSet (localDiskDomain r d) :=
    (MeasurableSet.univ_pi fun _ => h₀).prod h₀
  unfold localDiskProduct
  exact disk_shift _ hU hT hsur hshift

theorem local_disk_shift_of_formula (h₀ : MeasurableSet {x | r x = 0})
    (hshift : ∀ q, (T q).val = a + q.val) :
    ((localDiskProduct (localIntegerHaar O) d).comap
      (Subtype.val : ↥(localDiskDomain r d) → _)).map T =
      (localDiskProduct (localIntegerHaar O) d).comap Subtype.val := by
  haveI := disk_product_measurable_add (Fin (d - 1) → O) O
  apply local_disk_shift h₀ _ _ hshift
  · have hval : Measurable (fun q => (T q).val) := by
      simp only [hshift]
      exact (measurable_const_add a).comp measurable_subtype_coe
    exact hval.subtype_mk (h := fun q => (T q).property)
  · let z : ↥(localDiskDomain r d) := ⟨(fun _ => 0,0),fun _ _ => map_zero r,map_zero r⟩
    have ha : a ∈ localDiskDomain r d := by
      have h := (T z).property
      rw [hshift, show z.val = 0 from rfl, add_zero] at h
      exact h
    intro y
    have hy : y.val - a ∈ localDiskDomain r d := by
      constructor
      · intro i hi
        change r (y.val.1 i - a.1 i) = 0
        rw [map_sub, show r (y.val.1 i) = 0 from y.property.1 i hi,
          show r (a.1 i) = 0 from ha.1 i hi, sub_zero]
      · change r (y.val.2 - a.2) = 0
        rw [map_sub, show r y.val.2 = 0 from y.property.2, show r a.2 = 0 from ha.2, sub_zero]
    refine ⟨⟨_,hy⟩,Subtype.ext ?_⟩
    rw [hshift, add_comm]
    exact sub_add_cancel _ _

end Manin
