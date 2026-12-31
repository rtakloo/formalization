import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Compactness.Compact

/-! Corollary 6.4. For one open embedding, the partition by translated
slices is automatic for a compact open tube. -/
namespace Manin
open Filter Set Topology

variable {G Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {U : Set G} [TopologicalSpace Y] {η : G → Y}

theorem locallyConstant_translated_tube (hc : IsCompact U) (ho : IsOpen U) :
    IsLocallyConstant (fun g : G => (fun x => g⁻¹ * x) '' U) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g => ?_
  have hf : ∀ᶠ h in 𝓝 g, ∀ x ∈ U, h * g⁻¹ * x ∈ U ∧ g * h⁻¹ * x ∈ U := by
    apply hc.eventually_forall_of_forall_eventually
    intro x hx
    have h₁ : Continuous (fun p : G × G => p.1 * g⁻¹ * p.2) :=
      (continuous_fst.mul continuous_const).mul continuous_snd
    have h₂ : Continuous (fun p : G × G => g * p.1⁻¹ * p.2) :=
      (continuous_const.mul continuous_fst.inv).mul continuous_snd
    exact ((h₁.tendsto (g,x)).eventually (ho.mem_nhds (by simpa using hx))).and
      ((h₂.tendsto (g,x)).eventually (ho.mem_nhds (by simpa using hx)))
  filter_upwards [hf] with h hh
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,(hh x hx).2,by simp [mul_assoc]⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,(hh x hx).1,by simp [mul_assoc]⟩

theorem exists_tube_labels [T2Space Y] [CompactSpace Y]
    (hc : IsCompact U) (ho : IsOpen U) (hi : Function.Injective η)
    (he : IsOpenMap η) (hη : Continuous η) :
    ∃ label : Y → Option (Set G), (Set.range label).Finite ∧
      (∀ a, IsClopen {y | label y = a}) ∧
      (∀ y, label y = none ↔ y ∉ η '' U) ∧
      ∀ g h, g ∈ U → h ∈ U → label (η g) = label (η h) →
        (fun x => g⁻¹ * x) '' U = (fun x => h⁻¹ * x) '' U := by
  classical
  let T := fun g : G => (fun x => g⁻¹ * x) '' U
  let label := fun y => if y ∈ η '' U then some (T (Function.invFun η y)) else none
  have ht : IsLocallyConstant T := locallyConstant_translated_tube hc ho
  have hg (g : G) (h : g ∈ U) : label (η g) = some (T g) := by
    rw [show label (η g) = _ from if_pos (mem_image_of_mem η h), Function.leftInverse_invFun hi g]
  have hl : IsLocallyConstant label := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun y => ?_
    by_cases hy : y ∈ η '' U
    · obtain ⟨g,h,rfl⟩ := hy
      apply Eventually.filter_mono (he.nhds_le g)
      rw [eventually_map]
      filter_upwards [ho.mem_nhds h, ht.eventually_eq g] with k hk hkg
      rw [hg k hk,hg g h,hkg]
    · filter_upwards [(hc.image hη).isClosed.isOpen_compl.mem_nhds hy] with z hz
      exact (if_neg (show z ∉ η '' U from hz)).trans (if_neg hy).symm
  refine ⟨label,hl.range_finite,hl.isClopen_fiber,?_,fun g k h h' hsame => ?_⟩
  · intro y
    by_cases hy : y ∈ η '' U
    · rw [show label y = some (T (Function.invFun η y)) from if_pos hy]
      exact ⟨fun h => (by cases h), fun h => (h hy).elim⟩
    · exact ⟨fun _ => hy, fun _ => if_neg hy⟩
  · rw [hg _ h,hg _ h'] at hsame
    exact Option.some.inj hsame

end Manin
