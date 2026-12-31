import Manin.BoundaryPole
import Manin.IdentitySection

/-! Corollary 6.4. Apply the pole argument to a nonzero regular
section vanishing at a rational point of the open orbit. -/
namespace Manin
open AlgebraicGeometry CategoryTheory

universe u

theorem boundary_pole_of_identity {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) [AlgebraicGeometry.IsIntegral X] [UniversallyClosed f]
    [IsLocallyNoetherian X] (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    {V : X.Opens} [Nonempty V] {s : Γ(X,V)}
    (e : Spec (.of K) ⟶ X) (he : e ≫ f = 𝟙 _)
    (hV : ⊤ ≤ e ⁻¹ᵁ V) (hs : s ≠ 0) (hzero : (e.appLE V ⊤ hV).hom s = 0) :
    ∃ (x : X) (m : ℕ), BoundaryPole V s x m :=
  boundary_pole_of_no_extension hn (no_extension_of_identity f e he hV hs hzero)

end Manin
