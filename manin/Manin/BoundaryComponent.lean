import Manin.BoundaryGeneric

/-! A codimension-one point outside the orbit is the generic point
of an irreducible component of the boundary in its subspace topology. -/
namespace Manin
open AlgebraicGeometry

theorem component_of_no_generalization {A : Type*} [TopologicalSpace A] [QuasiSober A]
    (x : A) (h : ∀ y : A, y ⤳ x → y = x) :
    closure ({x} : Set A) ∈ irreducibleComponents A := by
  refine ⟨isIrreducible_singleton.closure, ?_⟩
  intro T hT hle
  have he : hT.genericPoint = x :=
    h _ (hT.isGenericPoint_genericPoint_closure.specializes
      (subset_closure (hle (subset_closure (Set.mem_singleton x)))))
  rw [← he,hT.genericPoint_closure_eq]
  exact subset_closure

theorem boundary_component_of_dim_one {X : Scheme} [AlgebraicGeometry.IsIntegral X]
    {V : X.Opens} [Nonempty V] (x : ↥((V : Set X)ᶜ))
    (hd : ringKrullDim (X.presheaf.stalk x.val) = 1) :
    closure ({x} : Set ↥((V : Set X)ᶜ)) ∈ irreducibleComponents ↥((V : Set X)ᶜ) := by
  haveI := V.isOpen.isClosed_compl.isClosedEmbedding_subtypeVal.quasiSober
  apply component_of_no_generalization
  exact fun y hy => Subtype.ext
    (boundary_eq_of_specializes_dim_one (V := V) hd y.property (hy.map continuous_subtype_val))

end Manin
