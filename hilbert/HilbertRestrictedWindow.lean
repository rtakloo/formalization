import Mathlib.Topology.Algebra.RestrictedProduct
import Mathlib.Topology.Algebra.Indicator
import Mathlib.Topology.Algebra.Support
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Complex.Basic

/-! §24. A cylinder in the restricted product forces all omitted
coordinates into their designated sets. Compactness of a box in that
cylinder is proved within a principal stage of the restricted product. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Filter Topology RestrictedProduct
open scoped Classical
variable {ι : Type} {G : ι → Type} (A : ∀ i, Set (G i)) (s : Finset ι)
local notation "P" => RestrictedProduct G A cofinite

def restrictedWindow : Set P := {x | ∀ i, i ∉ s → x i ∈ A i}

variable [∀ i, TopologicalSpace (G i)]

theorem restricted_eval (i : ι) : Continuous (fun x : P => x i) :=
  (continuous_apply i).comp continuous_coe

theorem restricted_window_clopen (ho : ∀ i, IsOpen (A i)) (hc : ∀ i, IsClosed (A i)) :
    IsClopen (restrictedWindow A s) := by
  have he : restrictedWindow A s =
      ⋂ i, ⋂ (_ : i ∉ s), (fun x : P => x i) ⁻¹' A i := by
    ext x
    simp only [restrictedWindow, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage]
  refine ⟨?_,isOpen_forall_imp_mem ho (p := fun i => i ∉ s)⟩
  rw [he]
  exact isClosed_iInter fun i => isClosed_iInter fun _ => (hc i).preimage (restricted_eval A i)

theorem restricted_box_compact (B : ∀ i, Set (G i)) (hb : ∀ i, IsCompact (B i))
    (hout : ∀ i ∉ s, B i ⊆ A i) :
    IsCompact {x : P | ∀ i, x i ∈ B i} := by
  let S : Set ι := (s : Set ι)ᶜ
  have hS : cofinite ≤ 𝓟 S := by
    rw [le_principal_iff,mem_cofinite]
    simp [S]
  let Q := RestrictedProduct G A (𝓟 S)
  let U := {x : Q | ∀ i, x i ∈ B i}
  have hu : IsCompact U := by
    rw [(isEmbedding_coe_of_principal (R:=G) (A:=A) (S:=S)).isCompact_iff]
    have eq : ((↑) : Q → ∀ i, G i) '' U = {x : ∀ i, G i | ∀ i, x i ∈ B i} := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact hy
      intro hx
      exact ⟨⟨x,show ∀ i ∈ S, x i ∈ A i from fun i hi => hout i hi (hx i)⟩,hx,rfl⟩
    rw [eq]
    exact isCompact_pi_infinite hb
  have eq : inclusion G A hS '' U = {x : P | ∀ i, x i ∈ B i} := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    intro hx
    exact ⟨⟨x,show ∀ i ∈ S, x i ∈ A i from fun i hi => hout i hi (hx i)⟩,hx,rfl⟩
  rw [← eq]
  exact hu.image (continuous_inclusion hS)

section Countability
open Topology Filter RestrictedProduct Set TopologicalSpace
open scoped Filter
theorem restricted_countable {ι : Type} [Countable ι] {R : ι → Type}
    [∀ i, TopologicalSpace (R i)] [∀ i, SecondCountableTopology (R i)]
    {A : ∀ i, Set (R i)} (ha : ∀ i, IsOpen (A i)) :
    SecondCountableTopology (Πʳ i, [R i, A i]) := by
  classical
  have hS (s : Finset ι) : cofinite ≤ 𝓟 (s : Set ι)ᶜ := by
    rw [le_principal_iff, mem_cofinite, compl_compl]
    exact s.finite_toSet
  let U := fun s => range (inclusion R A (hS s))
  letI : ∀ s, SecondCountableTopology (U s) := fun s => by
    have he := isEmbedding_inclusion_principal (R := R) (A := A) (hS s)
    letI : SecondCountableTopology (Πʳ i, [R i, A i]_[𝓟 (s : Set ι)ᶜ]) :=
      isEmbedding_coe_of_principal.secondCountableTopology
    exact he.toHomeomorph.symm.isEmbedding.secondCountableTopology
  apply secondCountableTopology_of_countable_cover
    (U := U) (fun s => (isOpenEmbedding_inclusion_principal ha (hS s)).isOpen_range)
  apply Set.eq_univ_of_forall
  intro x
  have h : {i | x i ∉ A i}.Finite := x.2
  refine mem_iUnion.mpr ⟨h.toFinset,?_⟩
  rw [show U _ = _ from range_inclusion R A (hS h.toFinset)]
  apply eventually_principal.mpr
  simp
end Countability
end QuadraticTwists.Hilbert.Hecke
