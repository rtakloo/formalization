import Manin.SliceTubeLabels

/-! Proposition 9.2, Step 2. The translated unipotent slices are
restrictions of translates in the direct product of the two groups.
A partition by their values suffices for averaging over the full slice. -/

namespace Manin

open Filter Set Topology

variable {T N : Type*} [Group T] [Group N]

noncomputable def relativeSlice (Ω : Set (T × N)) (p : T × N) : Set N :=
  (fun u => p.2⁻¹ * u) '' {u | (p.1, u) ∈ Ω}

theorem relative_slice_preimage (Ω : Set (T × N)) (p : T × N) :
    relativeSlice Ω p =
      (fun n : N => ((1 : T), n)) ⁻¹' ((fun z => p⁻¹ * z) '' Ω) := by
  apply Set.ext
  intro n
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(p.1, u), hu, Prod.ext (inv_mul_cancel p.1) rfl⟩
  · rintro ⟨z, hz, he⟩
    change p⁻¹ * z = (1, n) at he
    have he' : z = p * (1, n) := by rw [← he, mul_inv_cancel_left]
    rw [he'] at hz
    change (p.1 * 1, p.2 * n) ∈ Ω at hz
    rw [mul_one] at hz
    exact ⟨p.2 * n, hz, inv_mul_cancel_left _ _⟩

variable [TopologicalSpace T] [TopologicalSpace N] {Ω : Set (T × N)}

omit [Group T] [Group N] in
theorem relative_slice_compact_open [T1Space T] (hc : IsCompact Ω) (ho : IsOpen Ω) (t : T) :
    IsCompact {u : N | (t,u) ∈ Ω} ∧ IsOpen {u : N | (t,u) ∈ Ω} := by
  have h : Continuous (fun n : N => (t, n)) := continuous_const.prodMk continuous_id
  refine ⟨?_, ho.preimage h⟩
  have he : {u : N | (t,u) ∈ Ω} = Prod.snd '' (Ω ∩ Prod.fst ⁻¹' {t}) := by
    apply Set.ext
    intro u
    constructor
    · intro hu
      exact ⟨(t,u), ⟨hu,rfl⟩, rfl⟩
    · rintro ⟨⟨s,v⟩,⟨hv,hs⟩,hu⟩
      change s = t at hs
      change v = u at hu
      subst s
      subst v
      exact hv
  rw [he]
  exact (hc.inter_right (isClosed_singleton.preimage continuous_fst)).image continuous_snd

variable [IsTopologicalGroup T] [IsTopologicalGroup N]

theorem relative_slice_locally_constant (hc : IsCompact Ω) (ho : IsOpen Ω) :
    IsLocallyConstant (relativeSlice Ω) := by
  have he : relativeSlice Ω = (fun S : Set (T × N) => (fun n : N => ((1 : T), n)) ⁻¹' S) ∘
      (fun p : T × N => (fun z => p⁻¹ * z) '' Ω) :=
    funext (relative_slice_preimage Ω)
  rw [he]
  exact (locallyConstant_translated_tube hc ho).comp _

theorem relative_slice_partition (hc : IsCompact Ω) (ho : IsOpen Ω) :
    (Set.range (fun p : Ω => relativeSlice Ω p.val)).Finite ∧
      ∀ S : Set N, IsClopen {p : Ω | relativeSlice Ω p.val = S} := by
  letI : CompactSpace ↥Ω := isCompact_iff_compactSpace.mp hc
  have h : IsLocallyConstant (fun p : Ω => relativeSlice Ω p.val) :=
    (relative_slice_locally_constant hc ho).comp_continuous continuous_subtype_val
  exact ⟨h.range_finite, h.isClopen_fiber⟩

/-- The ambient labels are directly usable with the slice operators.
The complement carries its own label even when the tube is empty. -/
theorem exists_relative_tube_labels {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {η : T × N → Y} (hc : IsCompact Ω) (ho : IsOpen Ω) (hi : Function.Injective η)
    (he : IsOpenMap η) (hη : Continuous η) :
    ∃ label : Y → Option (Set N), (Set.range label).Finite ∧
      (∀ a, IsClopen {y | label y = a}) ∧ (∀ y, label y = none ↔ y ∉ η '' Ω) ∧
      ∀ t n s m, (t,n) ∈ Ω → (s,m) ∈ Ω → label (η (t,n)) = label (η (s,m)) →
        (fun u => n⁻¹ * u) '' {u | (t,u) ∈ Ω} = (fun u => m⁻¹ * u) '' {u | (s,u) ∈ Ω} := by
  classical
  let label := fun y => if y ∈ η '' Ω then some (relativeSlice Ω (Function.invFun η y)) else none
  have ht := relative_slice_locally_constant hc ho
  have hg (p : T × N) (h : p ∈ Ω) : label (η p) = some (relativeSlice Ω p) := by
    rw [show label (η p) = _ from if_pos (mem_image_of_mem η h), Function.leftInverse_invFun hi p]
  have hl : IsLocallyConstant label := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun y => ?_
    by_cases hy : y ∈ η '' Ω
    · obtain ⟨p,hp,rfl⟩ := hy
      apply Eventually.filter_mono (he.nhds_le p)
      rw [eventually_map]
      filter_upwards [ho.mem_nhds hp, ht.eventually_eq p] with z hz hzp
      rw [hg z hz, hg p hp, hzp]
    · filter_upwards [(hc.image hη).isClosed.isOpen_compl.mem_nhds hy] with z hz
      exact (if_neg (show z ∉ η '' Ω from hz)).trans (if_neg hy).symm
  refine ⟨label, hl.range_finite, hl.isClopen_fiber, ?_, fun t n s m h k hsame => ?_⟩
  · intro y
    by_cases hy : y ∈ η '' Ω
    · rw [show label y = some (relativeSlice Ω (Function.invFun η y)) from if_pos hy]
      exact ⟨fun h => (by cases h), fun h => (h hy).elim⟩
    · exact ⟨fun _ => hy, fun _ => if_neg hy⟩
  · rw [hg _ h, hg _ k] at hsame
    exact Option.some.inj hsame

end Manin
