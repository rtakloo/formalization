import Manin.ChartExtension
import Manin.ChartPole
import Manin.UniformPole

/-! Corollary 6.4 and Lemma 6.3. A regular function that fails to
extend has a positive pole order at a codimension-one boundary point. -/
namespace Manin
open AlgebraicGeometry CategoryTheory

variable {X : Scheme} [AlgebraicGeometry.IsIntegral X]
    {V : X.Opens} [Nonempty V]

theorem domain_of_integral_stalk (x : X) : IsDomain (X.presheaf.stalk x) :=
  Function.Injective.isDomain (algebraMap (X.presheaf.stalk x) X.functionField)
    (IsFractionRing.injective _ _)

attribute [local instance] domain_of_integral_stalk

def BoundaryPole (V : X.Opens) [Nonempty V] (s : Γ(X,V)) (x : X) (m : ℕ) : Prop :=
  x ∉ V ∧ ringKrullDim (X.presheaf.stalk x) = 1 ∧
  IsDiscreteValuationRing (X.presheaf.stalk x) ∧ 0 < m ∧
  ∀ t : X.presheaf.stalk x, Irreducible t → ∃ u : (X.presheaf.stalk x)ˣ,
    X.germToFunctionField V s * algebraMap (X.presheaf.stalk x) X.functionField t ^ m =
      algebraMap (X.presheaf.stalk x) X.functionField (u : X.presheaf.stalk x)

theorem boundary_pole_of_no_extension [IsLocallyNoetherian X]
    (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {s : Γ(X,V)}
    (h : ¬ ∃ t : Γ(X, ⊤), X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op t = s) :
    ∃ (x : X) (m : ℕ), BoundaryPole V s x m := by
  obtain ⟨U,hU,hne,hbad⟩ := bad_affine_chart_of_no_extension h
  obtain ⟨x,_,hx,hN,hd,hpole⟩ := exists_chart_pole_of_regular_on_open hU
    (fun y => hn y) (O := V) (f := X.germToFunctionField V s) hbad ⟨s,rfl⟩
  haveI := hn x
  haveI := discrete_of_normal_dim_one (X.presheaf.stalk x) hd
  obtain ⟨m,hm,he⟩ := pole_order_all_parameters (X.presheaf.stalk x) hpole
  exact ⟨x,m,hx,hd,inferInstance,hm,he⟩

end Manin
