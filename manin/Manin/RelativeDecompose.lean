import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Choose

/-! Conclusion in case (S). A clopen subset of a compact product is a
finite disjoint union of nonempty clopen rectangles. The factors need
not be totally disconnected. -/

namespace Manin

open Set Filter Topology
open scoped Classical

variable {ι : Type*} {Y : ι → Type*}

/-- The membership profile of one coordinate, with all other coordinates
allowed to vary. -/
noncomputable def relativeProfile (B : Set (∀ v, Y v)) (v : ι) (a : Y v) :
    (∀ w, Y w) → Prop :=
  fun x => Function.update x v a ∈ B

variable {B : Set (∀ v, Y v)}

/-- Replace any finite collection of coordinates having the same profiles. -/
theorem relative_profile_replace {x y : ∀ v, Y v} (hx : x ∈ B) (S : Finset ι)
    (h : ∀ v ∈ S, relativeProfile B v (x v) = relativeProfile B v (y v)) :
    ∃ w ∈ B, (∀ v ∈ S, w v = y v) ∧ (∀ v ∉ S, w v = x v) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨x,hx,by simp,fun _ _ => rfl⟩
  | @insert i S hi ih =>
    obtain ⟨w,hw,hin,hout⟩ := ih (fun v hv => h v (Finset.mem_insert_of_mem hv))
    have he := congrFun (h i (Finset.mem_insert_self i S)) w
    change (Function.update w i (x i) ∈ B) = (Function.update w i (y i) ∈ B) at he
    rw [← hout i hi, Function.update_eq_self] at he
    refine ⟨Function.update w i (y i), he.mp hw, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl|hv'
      · exact Function.update_self _ _ _
      · rw [Function.update_of_ne (show v ≠ i from fun e => hi (e ▸ hv')), hin v hv']
    · intro v hv
      have hne : v ≠ i := fun e => hv (Finset.mem_insert.mpr (Or.inl e))
      rw [Function.update_of_ne hne, hout v (fun h => hv (Finset.mem_insert_of_mem h))]

variable [∀ v, TopologicalSpace (Y v)] [∀ v, CompactSpace (Y v)]

theorem relative_profile_locally_constant (hB : IsClopen B) (v : ι) :
    IsLocallyConstant (relativeProfile B v) := by
  have hm : IsLocallyConstant (fun x : ∀ i, Y i => x ∈ B) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
    by_cases hx : x ∈ B
    · exact (hB.isOpen.eventually_mem hx).mono fun _ h => propext (iff_of_true h hx)
    · exact (hB.isClosed.isOpen_compl.eventually_mem hx).mono
        fun _ h => propext (iff_of_false h hx)
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun a => ?_
  have hu : ∀ᶠ b in 𝓝 a, ∀ x ∈ (univ : Set (∀ i, Y i)),
      relativeProfile B v b x = relativeProfile B v a x := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    have h₁ : Continuous (fun p : Y v × (∀ i, Y i) => Function.update p.2 v p.1) :=
      continuous_snd.update v continuous_fst
    have h₂ : Continuous (fun p : Y v × (∀ i, Y i) => Function.update p.2 v a) :=
      continuous_snd.update v continuous_const
    exact (((hm.comp_continuous h₁).eventually_eq (a,x)).and
      ((hm.comp_continuous h₂).eventually_eq (a,x))).mono fun _ h => h.1.trans h.2.symm
  exact hu.mono fun _ h => funext fun x => h x (mem_univ _)

/-- A finite subcover by basic open sets yields a common finite support. -/
theorem relative_clopen_support (hB : IsClopen B) :
    ∃ S : Finset ι, ∀ x ∈ B, ∀ y : (∀ v, Y v), (∀ v ∈ S, x v = y v) → y ∈ B := by
  choose s U hU hs using fun x : B => isOpen_pi_iff.mp hB.isOpen x.val x.property
  let V (x : B) := Set.pi (s x : Set ι) (U x)
  have ho : ∀ x, IsOpen (V x) :=
    fun x => isOpen_set_pi (s x).finite_toSet fun v hv => (hU x v hv).1
  have hc : B ⊆ ⋃ x, V x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,fun v hv => (hU ⟨x,hx⟩ v hv).2⟩
  obtain ⟨t,ht⟩ := hB.isClosed.isCompact.elim_finite_subcover V ho hc
  refine ⟨t.biUnion s, ?_⟩
  intro x hx y he
  obtain ⟨a,ha,hax⟩ := mem_iUnion₂.mp (ht hx)
  apply hs a
  intro v hv
  rw [← he v (Finset.mem_biUnion.mpr ⟨a,ha,hv⟩)]
  exact hax v hv

theorem relative_decompose (hB : IsClopen B) :
    ∃ (S : Finset ι) (I : Type) (_ : Fintype I) (C : I → ∀ v, Set (Y v)),
      (∀ i v, IsClopen (C i v) ∧ (C i v).Nonempty) ∧
      (∀ i v, v ∉ S → C i v = univ) ∧
      Pairwise (fun i j => Disjoint (Set.pi univ (C i)) (Set.pi univ (C j))) ∧
      B = ⋃ i, Set.pi univ (C i) := by
  obtain ⟨S,hS⟩ := relative_clopen_support hB
  let T := fun x : (∀ v, Y v) => fun v : S => relativeProfile B v.val (x v.val)
  let H := fun x : B => T x.val
  have hT : IsLocallyConstant T := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
    have hall : ∀ᶠ y in 𝓝 x, ∀ v : S, T y v = T x v :=
      eventually_all.mpr fun v =>
        ((relative_profile_locally_constant hB v.val).comp_continuous
          (continuous_apply v.val)).eventually_eq x
    exact hall.mono fun _ h => funext h
  have hH : IsLocallyConstant H := hT.comp_continuous continuous_subtype_val
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hB.isClosed.isCompact
  letI : Fintype (Set.range H) := hH.range_finite.fintype
  let e := Fintype.equivFin (Set.range H)
  let I := Fin (Fintype.card (Set.range H))
  have hex (i : I) : ∃ a : B, T a.val = (e.symm i).val := (e.symm i).property
  choose a ha using hex
  let C := fun (i : I) (v : ι) => if v ∈ S then
    {b : Y v | relativeProfile B v b = relativeProfile B v ((a i).val v)} else univ
  have hmem (i : I) (x : ∀ v, Y v) :
      x ∈ Set.pi univ (C i) ↔ T x = (e.symm i).val := by
    rw [← ha i]
    constructor
    · intro hx
      funext v
      simpa only [C,if_pos v.property,mem_setOf_eq] using hx v.val (mem_univ _)
    · intro he v _
      by_cases hv : v ∈ S
      · simpa only [C,if_pos hv,mem_setOf_eq] using congrFun he ⟨v,hv⟩
      · simp [C,hv]
  refine ⟨S,I,inferInstance,C,?_,?_,?_,?_⟩
  · intro i v
    refine ⟨?_, (a i).val v, (hmem i (a i).val).mpr (ha i) v (mem_univ _)⟩
    by_cases hv : v ∈ S
    · simp only [C,if_pos hv]
      exact (relative_profile_locally_constant hB v).isClopen_fiber _
    · simpa only [C,if_neg hv] using (isClopen_univ : IsClopen (univ : Set (Y v)))
  · intro i v hv
    simp only [C,if_neg hv]
  · intro i j hij
    refine Set.disjoint_left.mpr fun x hi hj => hij (e.symm.injective (Subtype.ext ?_))
    exact ((hmem i x).mp hi).symm.trans ((hmem j x).mp hj)
  · ext x
    constructor
    · intro hx
      let r : Set.range H := ⟨T x,⟨x,hx⟩,rfl⟩
      refine mem_iUnion.mpr ⟨e r,(hmem _ _).mpr ?_⟩
      exact congrArg Subtype.val (e.symm_apply_apply r).symm
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      have he := (ha i).trans ((hmem i x).mp hi).symm
      obtain ⟨w,hw,hwx,_⟩ := relative_profile_replace (x := (a i).val) (y := x)
        (a i).property S (fun v hv => congrFun he ⟨v,hv⟩)
      exact hS w hw x hwx

end Manin
