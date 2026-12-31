import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-! Theorem 10.1, Step 1. Move one factor out of a finite block and
retain the distribution of the remaining variables. The presentation
may be many-to-one. -/
namespace Manin
open MeasureTheory Set
open scoped Classical

variable {I : Type*} [Fintype I] {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    (dx : ∀ i, Measure (X i)) [∀ i, SigmaFinite (dx i)]

theorem big_single_factor (k : I) :
    MeasurePreserving (fun x : (∀ i, X i) => (x k,fun i : {i // i ≠ k} => x i))
      (Measure.pi dx) ((dx k).prod (Measure.pi (fun i : {i // i ≠ k} => dx i))) := by
  letI : Unique {i // i = k} := ⟨⟨⟨k,rfl⟩⟩,fun i => Subtype.ext i.property⟩
  letI : Fintype {i // i = k} := Subtype.fintype (fun i => i = k)
  have hp := measurePreserving_piEquivPiSubtypeProd dx (fun i => i = k)
  have hl := measurePreserving_piUnique (X := fun i : {i // i = k} => X i.val) (fun i : {i // i = k} => dx i)
  have hr := MeasurePreserving.id (Measure.pi (fun i : {i // i ≠ k} => dx i))
  have hq := hl.prod hr
  have hm := hq.comp hp
  exact hm

variable {Z D R : Type*} [MeasurableSpace Z] [MeasurableSpace D] [MeasurableSpace R]
    {m : Measure Z} [SFinite m] {μ : Measure D}
    {p : Z × (∀ i, X i) → D}

theorem big_delete_product (k : I) (hp : Measurable p) (hμ : μ = (m.prod (Measure.pi dx)).map p)
    {g : D → X k × R} (hg : Measurable g)
    {r : (∀ i : {i // i ≠ k}, X i) × Z → R} (hr : Measurable r)
    (he : ∀ z x, g (p (z,x)) = (x k,r (fun i => x i,z))) :
    ∃ ν : Measure R, SFinite ν ∧ μ.map g = (dx k).prod ν := by
  let τ := Measure.pi (fun i : {i // i ≠ k} => dx i)
  let ν := (τ.prod m).map r
  have hν : MeasurePreserving r (τ.prod m) ν := ⟨hr,rfl⟩
  have h1 := ((big_single_factor dx k).prod (MeasurePreserving.id m)).comp
    (Measure.measurePreserving_swap (μ := m) (ν := Measure.pi dx))
  have h2 := (measurePreserving_prodAssoc (dx k) τ m).comp h1
  have h3 := ((MeasurePreserving.id (dx k)).prod hν).comp h2
  refine ⟨ν,inferInstance,?_⟩
  rw [hμ,Measure.map_map hg hp]
  have heq : g ∘ p = fun z => (z.2 k,r (fun i => z.2 i,z.1)) := by
    funext z
    exact he z.1 z.2
  rw [heq]
  exact h3.map_eq

end Manin
