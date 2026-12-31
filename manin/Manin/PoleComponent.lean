import Manin.PoleAtIdentity
import Manin.BoundaryComponent
import Manin.PoleNeighborhood

/-! Lemma 6.3 and Corollary 6.4. A boundary component with the local
equation of a pole for a section vanishing at the identity. -/
namespace Manin
open AlgebraicGeometry CategoryTheory

universe u

variable {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    {V : X.Opens} [Nonempty V] {s : Γ(X,V)}

attribute [local instance] domain_of_integral_stalk

/-- The numerator is a unit on an affine neighborhood of the generic point.
The denominator parameter generates the maximal ideal at the generic point. -/
def PoleEquation (V : X.Opens) [Nonempty V] (s : Γ(X,V)) (x : X) (m : ℕ) : Prop :=
  ∀ T : X.Opens, x ∈ T → ∃ (W : X.Opens) (hx : x ∈ W) (_ : Nonempty W),
    IsAffineOpen W ∧ W ≤ T ∧ ∃ a b : Γ(X,W),
      IsLocalRing.maximalIdeal (X.presheaf.stalk x) = Ideal.span {X.presheaf.germ W x hx a} ∧
      IsUnit b ∧ X.germToFunctionField V s * X.germToFunctionField W a ^ m =
        X.germToFunctionField W b

theorem pole_equation_of_boundary_pole {x : X} {m : ℕ} (hp : BoundaryPole V s x m) :
    PoleEquation V s x m := by
  intro T hx
  obtain ⟨_,_,hd,_,hall⟩ := hp
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk x)
  obtain ⟨u,he⟩ := hall t ht
  obtain ⟨W,hw,hn,ha,hle,a,b,hg,_,hu,heq⟩ :=
    pole_affine_neighborhood x hx t u (X.germToFunctionField V s) m he
  refine ⟨W,hw,hn,ha,hle,a,b,?_,hu,heq⟩
  rw [hg]
  exact (IsDiscreteValuationRing.irreducible_iff_uniformizer t).mp ht

theorem pole_component_of_identity {K : Type u} [Field K]
    (f : X ⟶ Spec (.of K)) [UniversallyClosed f] [IsLocallyNoetherian X]
    (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (e : Spec (.of K) ⟶ X) (he : e ≫ f = 𝟙 _)
    (hV : ⊤ ≤ e ⁻¹ᵁ V) (hs : s ≠ 0) (hzero : (e.appLE V ⊤ hV).hom s = 0) :
    ∃ (x : ↥((V : Set X)ᶜ)) (m : ℕ), 0 < m ∧
      closure ({x} : Set ↥((V : Set X)ᶜ)) ∈ irreducibleComponents ↥((V : Set X)ᶜ) ∧
      BoundaryPole V s x.val m ∧ PoleEquation V s x.val m := by
  obtain ⟨x,m,hp⟩ := boundary_pole_of_identity f hn e he hV hs hzero
  exact ⟨⟨x,hp.1⟩,m,hp.2.2.2.1,boundary_component_of_dim_one (V := V) ⟨x,hp.1⟩ hp.2.1,hp,
    pole_equation_of_boundary_pole hp⟩

end Manin
