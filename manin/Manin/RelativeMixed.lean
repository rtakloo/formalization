import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Prod

/-! Section 9. Left Haar measure and unfolding in mixed coordinates.
The point (a,n) denotes a*n. A left translation thus acts by a
permutation of torus coordinates and left translations on each fiber. -/
namespace Manin

open MeasureTheory Set Filter
open scoped Pointwise

variable {T N G : Type*} [Group T] [Group N] [Group G]
  [MeasurableSpace T] [MeasurableSpace N] [MeasurableSpace G]
  [Countable T] [MeasurableSingletonClass T]
  (e : T × N ≃ᵐ G) {c : T → N → N}

theorem relative_mixed_invariant [MeasurableMul T] [MeasurableMul N] [MeasurableMul G]
    (dn : Measure N) [SFinite dn] [dn.IsMulLeftInvariant]
    (hmul : ∀ a n b m, e (a,n) * e (b,m) = e (a*b, c b n*m)) :
    (((Measure.count : Measure T).prod dn).map e).IsMulLeftInvariant := by
  constructor
  intro g
  obtain ⟨⟨a,n⟩,rfl⟩ := e.surjective g
  let F : T × N → T × N := fun z => (a*z.1, c z.1 n*z.2)
  have he : (e (a,n) * ·) ∘ e = e ∘ F := by
    funext z
    exact hmul a n z.1 z.2
  have hf : Measurable F := by
    have h : F = e.symm ∘ ((e (a,n) * ·) ∘ e) := by
      rw [he]
      funext z
      exact (e.symm_apply_apply _).symm
    rw [h]
    exact e.symm.measurable.comp ((measurable_const_mul _).comp e.measurable)
  have hp : MeasurePreserving F ((Measure.count : Measure T).prod dn)
      ((Measure.count : Measure T).prod dn) :=
    (measurePreserving_mul_left Measure.count a).skew_product
      (g := fun b m => c b n*m) (measurable_snd.comp hf)
      (Eventually.of_forall fun b => (measurePreserving_mul_left dn (c b n)).map_eq)
  rw [Measure.map_map (measurable_const_mul _) e.measurable, he,
    ← Measure.map_map e.measurable hf, hp.map_eq]

variable {Γ : Subgroup N} {Δ : Subgroup G} {s : Set N}

omit [Countable T] [MeasurableSingletonClass T] in
theorem relative_mixed_translate
    (hmul : ∀ a n b m, e (a,n) * e (b,m) = e (a*b, c b n*m))
    (h1 : ∀ n, c 1 n = n) {δ : Δ} {a : T} {w : Γ} (hδ : (δ : G) = e (a,(w : N))) :
    δ • (e '' (({1} : Set T) ×ˢ s)) = e '' ({a} ×ˢ (w • s)) := by
  ext g
  constructor
  · rintro ⟨_,⟨⟨b,m⟩,h,rfl⟩,rfl⟩
    have hb : b = 1 := h.1
    subst b
    refine ⟨(a,(w : N)*m),⟨rfl,⟨m,h.2,rfl⟩⟩,?_⟩
    change e _ = (δ : G) * e (1,m)
    rw [hδ,hmul,h1,mul_one]
  · rintro ⟨⟨b,n⟩,h,rfl⟩
    have hb : b = a := h.1
    subst b
    obtain ⟨m,hm,he⟩ := h.2
    change (w : N)*m = n at he
    subst n
    refine ⟨e (1,m),⟨(1,m),⟨rfl,hm⟩,rfl⟩,?_⟩
    change (δ : G) * e (1,m) = e _
    rw [hδ,hmul,h1,mul_one]

omit [Countable T] in
theorem relative_mixed_domain {dn : Measure N} [SFinite dn]
    (hmul : ∀ a n b m, e (a,n) * e (b,m) = e (a*b, c b n*m))
    (h1 : ∀ n, c 1 n = n) (hlattice : ∀ a n, e (a,n) ∈ Δ ↔ n ∈ Γ)
    (hs : IsFundamentalDomain Γ s dn) :
    IsFundamentalDomain Δ (e '' (({1} : Set T) ×ˢ s))
      (((Measure.count : Measure T).prod dn).map e) := by
  constructor
  · rw [e.image_eq_preimage]
    exact ((measurableSet_singleton (1 : T)).nullMeasurableSet.prod
      hs.nullMeasurableSet).preimage (e.quasiMeasurePreserving_symm _)
  · apply e.measurableEmbedding.ae_map_iff.mpr
    have h : ∀ᵐ z ∂(Measure.count : Measure T).prod dn, ∃ w : Γ, w • z.2 ∈ s :=
      Measure.quasiMeasurePreserving_snd.ae hs.ae_covers
    refine h.mono ?_
    rintro ⟨a,n⟩ ⟨w,hw⟩
    let δ : Δ := ⟨e (1,(w : N)) * (e (a,1))⁻¹, Δ.mul_mem
      ((hlattice _ _).mpr w.property) (Δ.inv_mem ((hlattice _ _).mpr Γ.one_mem))⟩
    refine ⟨δ, (1,(w : N)*n), ⟨rfl,hw⟩,?_⟩
    change e (1,(w : N)*n) = e (1,(w : N)) * (e (a,1))⁻¹ * e (a,n)
    have he : e (a,n) = e (a,1) * e (1,n) := by rw [hmul,h1,mul_one,one_mul]
    rw [he,mul_assoc,inv_mul_cancel_left,hmul,h1,one_mul]
  · have hrep (δ : Δ) : ∃ (a : T) (w : Γ), (δ : G) = e (a,(w : N)) := by
      obtain ⟨⟨a,n⟩,he⟩ := e.surjective (δ : G)
      exact ⟨a,⟨n,(hlattice a n).mp (by rw [he]; exact δ.property)⟩,he.symm⟩
    intro δ δ' hne
    obtain ⟨a,w,ha⟩ := hrep δ
    obtain ⟨b,u,hb⟩ := hrep δ'
    change AEDisjoint _ (δ • (e '' (({1} : Set T) ×ˢ s))) (δ' • (e '' (({1} : Set T) ×ˢ s)))
    rw [relative_mixed_translate e hmul h1 ha,relative_mixed_translate e hmul h1 hb,
      AEDisjoint,e.map_apply,preimage_inter,e.injective.preimage_image,
      e.injective.preimage_image,prod_inter_prod,Measure.prod_prod]
    by_cases hab : a = b
    · have hw : w ≠ u := by
        intro h
        apply hne
        apply Subtype.ext
        rw [ha,hb,hab,h]
      have hz : dn ((w • s) ∩ (u • s)) = 0 := hs.aedisjoint hw
      rw [hz,mul_zero]
    · have hz : ({a} : Set T) ∩ {b} = ∅ := by
        ext x
        simp only [mem_inter_iff,mem_singleton_iff,mem_empty_iff_false,iff_false]
        exact fun h => hab (h.1.symm.trans h.2)
      rw [hz,measure_empty,zero_mul]

omit [Group N] [Group G] in
theorem relative_mixed_normalization {X : Type*} [MeasurableSpace X]
    {dn : Measure N} [SFinite dn] {p : G → X} {q : N → X}
    (hp : Measurable p) (hq : ∀ a n, p (e (a,n)) = q n) :
    ((((Measure.count : Measure T).prod dn).map e).restrict
      (e '' (({1} : Set T) ×ˢ s))).map p = (dn.restrict s).map q := by
  have hqm : Measurable q := by
    have he : q = fun n => p (e (1,n)) := funext fun n => (hq 1 n).symm
    rw [he]
    exact hp.comp (e.measurable.comp (measurable_const.prodMk measurable_id))
  have he : p ∘ e = q ∘ Prod.snd := funext fun z => hq z.1 z.2
  rw [e.measurableEmbedding.restrict_map,e.injective.preimage_image,
    ← Measure.prod_restrict,Measure.map_map hp e.measurable,he,
    ← Measure.map_map hqm measurable_snd,Measure.map_snd_prod,Measure.restrict_apply_univ,
    Measure.count_singleton,one_smul]

end Manin
