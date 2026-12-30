import Manin.SliceNorm
import Mathlib.Logic.Function.DependsOn
import Mathlib.Topology.LocallyConstant.Basic

/-! §6.1, Step 3. Partition by the realized tuples of local labels.
Each part has a representative, valid for every input to the slice operators. -/

namespace Manin

open Filter Topology
open scoped Classical

variable {ι E : Type*} {Y : ι → Type*}

/-- Agreement of the selected operators suffices even for a list with repetitions. -/
theorem sliceProduct_eq_of_local {A : ∀ v, Y v → E → E} {L : List ι}
    {y z : ∀ v, Y v} (he : ∀ v ∈ L, A v (y v) = A v (z v)) (Φ : E) :
    sliceProduct A L y Φ = sliceProduct A L z Φ := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    change A v (y v) (sliceProduct A L y Φ) = A v (z v) (sliceProduct A L z Φ)
    rw [he v (List.mem_cons_self ..), ih (fun w hw => he w (List.mem_cons_of_mem v hw))]

variable [∀ v, TopologicalSpace (Y v)] [∀ v, CompactSpace (Y v)]

/-- Use the range of the tuple of labels so that every cell is inhabited. -/
theorem exists_clopen_coordinate_partition {K : ι → Type*} (C : ∀ v, Y v → K v)
    (S : Finset ι) (hC : ∀ v ∈ S, IsLocallyConstant (C v)) :
    ∃ (n : ℕ) (U : Fin n → Set (∀ v, Y v)) (a : Fin n → ∀ v, Y v),
      (∀ y, ∃! j, y ∈ U j) ∧ (∀ j, IsClopen (U j)) ∧
      (∀ j, DependsOn (fun y => y ∈ U j) (↑S : Set ι)) ∧ (∀ j, a j ∈ U j) ∧
      ∀ y j, y ∈ U j → ∀ v ∈ S, C v (y v) = C v (a j v) := by
  let T : (∀ v, Y v) → ∀ v : S, K v := fun y v => C v (y v)
  have ht : IsLocallyConstant T := by
    refine (IsLocallyConstant.iff_eventually_eq T).mpr fun y => ?_
    have hall : ∀ᶠ z in 𝓝 y, ∀ v : S, T z v = T y v :=
      eventually_all.mpr fun v =>
        ((hC v v.property).comp_continuous (continuous_apply v.val)).eventually_eq y
    exact hall.mono fun _ h => funext h
  letI : Fintype (Set.range T) := ht.range_finite.fintype
  let e := Fintype.equivFin (Set.range T)
  let U := fun j => {y | T y = (e.symm j).val}
  have hex : ∀ j, ∃ y, y ∈ U j := fun j => (e.symm j).property
  choose a ha using hex
  refine ⟨_, U, a, ?_, fun j => ht.isClopen_fiber _, ?_, ha, ?_⟩
  · intro y
    let r : Set.range T := ⟨T y, y, rfl⟩
    refine ⟨e r, ?_, ?_⟩
    · change T y = (e.symm (e r)).val
      rw [e.symm_apply_apply]
    · intro j hj
      exact (e.symm_apply_eq.mp (show e.symm j = r from Subtype.ext (Eq.symm hj)))
  · intro j y z hyz
    have he : T y = T z := funext fun v => congrArg (C v.val) (hyz v.val v.property)
    change (T y = (e.symm j).val) = (T z = (e.symm j).val)
    rw [he]
  · intro y j hy v hv
    have he : T y = T (a j) := Eq.trans hy (Eq.symm (ha j))
    exact congrFun he ⟨v,hv⟩

theorem exists_slice_cylinder_partition (A : ∀ v, Y v → E → E) (L : List ι)
    (hA : ∀ v ∈ L, IsLocallyConstant (A v)) :
    ∃ (n : ℕ) (U : Fin n → Set (∀ v, Y v)) (a : Fin n → ∀ v, Y v),
      (∀ y, ∃! j, y ∈ U j) ∧ (∀ j, IsClopen (U j)) ∧
      (∀ j, DependsOn (fun y => y ∈ U j) (↑L.toFinset : Set ι)) ∧ (∀ j, a j ∈ U j) ∧
      ∀ y j, y ∈ U j → ∀ Φ, sliceProduct A L y Φ = sliceProduct A L (a j) Φ := by
  obtain ⟨n,U,a,hpart,hU,hdeps,ha,hc⟩ := exists_clopen_coordinate_partition
    (K := fun _ => E → E) A L.toFinset (fun v hv => hA v (List.mem_toFinset.mp hv))
  exact ⟨n,U,a,hpart,hU,hdeps,ha,fun y j hy => sliceProduct_eq_of_local
    (fun v hv => hc y j hy v (List.mem_toFinset.mpr hv))⟩

end Manin
