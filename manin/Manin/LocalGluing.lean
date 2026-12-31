import Mathlib.Topology.LocallyConstant.Basic

/-! Lemma 6.2. Each clopen chart can use its own second reduction.
The tag records the chart, with a separate value outside their union. -/

namespace Manin

open Set

variable {X J : Type*} {V : J → Set X} {Z : J → Type*}

/-- A single locally constant map encodes all the local reductions.
No chart has to be nonempty. -/
theorem exists_local_gluing [TopologicalSpace X] [Finite J]
    (hv : ∀ i, IsClopen (V i)) (hd : Pairwise fun i j => Disjoint (V i) (V j))
    (z : ∀ i, ↥(V i) → Z i) (hz : ∀ i, IsLocallyConstant (z i)) :
    ∃ f : X → Option (Σ i, Z i), IsLocallyConstant f ∧
      (∀ i (x : V i), f x = some ⟨i, z i x⟩) ∧
      (∀ x, f x = none ↔ ∀ i, x ∉ V i) := by
  classical
  let f : X → Option (Σ i, Z i) := fun x =>
    if h : ∃ i, x ∈ V i then some ⟨h.choose, z h.choose ⟨x, h.choose_spec⟩⟩ else none
  have hmem (i : J) (x : V i) : f x = some ⟨i, z i x⟩ := by
    have h : ∃ j, x.val ∈ V j := ⟨i, x.property⟩
    have he (j : J) (hj : x.val ∈ V j) :
        (⟨j, z j ⟨x.val, hj⟩⟩ : Σ l, Z l) = ⟨i, z i x⟩ := by
      have hji : j = i := by
        by_contra hne
        exact disjoint_left.mp (hd hne) hj x.property
      subst j
      rfl
    unfold f
    rw [dif_pos h]
    exact congrArg some (he h.choose h.choose_spec)
  have hout (x : X) : f x = none ↔ ∀ i, x ∉ V i := by
    constructor
    · intro hx i hi
      exact Option.some_ne_none _ ((hmem i ⟨x, hi⟩).symm.trans hx)
    · intro hx
      exact dif_neg (not_exists.mpr hx)
  refine ⟨f, (IsLocallyConstant.iff_exists_open _).mpr ?_, hmem, hout⟩
  intro x
  by_cases h : ∃ i, x ∈ V i
  · obtain ⟨i, hi⟩ := h
    let a : V i := ⟨x, hi⟩
    let U := {y : V i | z i y = z i a}
    refine ⟨Subtype.val '' U,
      (hv i).2.isOpenMap_subtype_val U ((hz i).isOpen_fiber (z i a)), ⟨a, rfl, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    change z i y = z i a at hy
    change f y = f a
    rw [hmem, hmem, hy]
  · refine ⟨(⋃ i, V i)ᶜ, (isClosed_iUnion_of_finite fun i => (hv i).1).isOpen_compl,
      fun hx => h (mem_iUnion.mp hx), ?_⟩
    intro y hy
    exact ((hout y).mpr fun i hi => hy (mem_iUnion.mpr ⟨i, hi⟩)).trans
      ((hout x).mpr (not_exists.mp h)).symm

/-- The first component of a present value recovers the chart index. -/
theorem local_gluing_tag {z : ∀ i, ↥(V i) → Z i} {f : X → Option (Σ i, Z i)}
    (hmem : ∀ i (x : V i), f x = some ⟨i, z i x⟩)
    (hout : ∀ x, f x = none ↔ ∀ i, x ∉ V i) (i : J) (x : X) :
    (f x).map Sigma.fst = some i ↔ x ∈ V i := by
  constructor
  · intro ht
    by_cases h : ∃ j, x ∈ V j
    · obtain ⟨j,hj⟩ := h
      have he : f x = some ⟨j, z j ⟨x,hj⟩⟩ := hmem j ⟨x,hj⟩
      rw [he] at ht
      have hji : j = i := Option.some.inj ht
      exact hji ▸ hj
    · rw [(hout x).mpr (not_exists.mp h)] at ht
      cases ht
  · intro hi
    rw [show f x = some ⟨i, z i ⟨x,hi⟩⟩ from hmem i ⟨x,hi⟩]
    rfl

end Manin
