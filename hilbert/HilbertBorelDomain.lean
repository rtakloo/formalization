import HilbertLeftProjection
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-! §24. Construct a Borel transversal by taking the first injective
open chart meeting each fiber. The partition is exact even before
discarding null sets, and does not depend on a Haar normalization. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory TopologicalSpace Set

section Selector
variable {X Y : Type} (q : X → Y) (U : ℕ → Set X)

def firstSheets : Set X :=
  ⋃ n, U n \ q ⁻¹' (⋃ m < n, q '' U m)

theorem firstSheets_measurable [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (cq : Continuous q) (oq : IsOpenMap q) (ho : ∀ n, IsOpen (U n)) :
    MeasurableSet (firstSheets q U) :=
  MeasurableSet.iUnion fun n => (ho n).measurableSet.diff
    ((isOpen_iUnion fun m => isOpen_iUnion fun _ => oq (U m) (ho m)).preimage cq).measurableSet

theorem firstSheets_unique (hi : ∀ n, InjOn q (U n)) (hc : ∀ x, ∃ n, x ∈ U n) (x : X) :
    ∃! y, y ∈ firstSheets q U ∧ q y = q x := by
  classical
  have h : ∃ n, q x ∈ q '' U n := by
    obtain ⟨n,hn⟩ := hc x
    exact ⟨n,x,hn,rfl⟩
  obtain ⟨y,hy,ey⟩ := Nat.find_spec h
  refine ⟨y,⟨mem_iUnion.mpr ⟨Nat.find h,hy,?_⟩,ey⟩,?_⟩
  · intro he
    obtain ⟨m,hm,he⟩ := mem_iUnion₂.mp (show q y ∈ ⋃ m < Nat.find h, q '' U m from he)
    exact Nat.find_min h hm (ey ▸ he)
  rintro z ⟨hz,ez⟩
  obtain ⟨n,hn,he⟩ := mem_iUnion.mp hz
  have hle : Nat.find h ≤ n := Nat.find_min' h ⟨z,hn,ez⟩
  have heq : Nat.find h = n := hle.eq_or_lt.resolve_right fun hlt =>
    he (mem_iUnion₂.mpr ⟨Nat.find h,hlt,y,hy,ey.trans ez.symm⟩)
  exact hi n hn (heq ▸ hy) (ez.trans ey.symm)

end Selector

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] (Γ : Subgroup G) [DiscreteTopology Γ]

theorem leftProjection_cover :
    ∃ U : ℕ → Set G, (∀ n, IsOpen (U n)) ∧
      (∀ n, InjOn (leftProjection Γ) (U n)) ∧ ∀ x, ∃ n, x ∈ U n := by
  choose V hx ho hi using leftProjection_chart Γ
  obtain ⟨T,hT,hU⟩ := isOpen_iUnion_countable V ho
  have hc (x : G) : ∃ t ∈ T, x ∈ V t := by
    have hm : x ∈ ⋃ t ∈ T, V t := by rw [hU]; exact mem_iUnion.mpr ⟨x,hx x⟩
    simpa only [mem_iUnion,exists_prop] using hm
  obtain ⟨t,ht,_⟩ := hc 1
  obtain ⟨f,hf⟩ := hT.exists_surjective ⟨t,ht⟩
  refine ⟨fun n => V (f n),fun n => ho _,fun n => hi _,?_⟩
  intro x
  obtain ⟨y,hy,he⟩ := hc x
  obtain ⟨n,hn⟩ := hf ⟨y,hy⟩
  exact ⟨n,by dsimp only; rw [hn]; exact he⟩

variable [MeasurableSpace G] [OpensMeasurableSpace G]

theorem exists_left_domain :
    ∃ D : Set G, MeasurableSet D ∧ (∀ x : G, ∃! γ : Γ, γ • x ∈ D) ∧
      ∀ μ : Measure G, IsFundamentalDomain Γ D μ := by
  obtain ⟨U,ho,hi,hc⟩ := leftProjection_cover Γ
  have hm := firstSheets_measurable _ U (leftProjection_cont Γ) (leftProjection_open Γ) ho
  have he (x : G) : ∃! γ : Γ, γ • x ∈ firstSheets (leftProjection Γ) U := by
    obtain ⟨y,⟨hy,ey⟩,hu⟩ := firstSheets_unique _ U hi hc x
    obtain ⟨γ,rfl⟩ := (leftProjection_fiber Γ _ _).mp ey
    refine ⟨γ,hy,?_⟩
    intro δ hδ
    exact Subtype.ext (mul_right_cancel (hu _ ⟨hδ,leftProjection_smul Γ δ x⟩))
  exact ⟨_,hm,he,fun _ => IsFundamentalDomain.mk' hm.nullMeasurableSet he⟩

end QuadraticTwists.Hilbert.Hecke
