import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-! §24. Restrict an ambient operator to an isometric copy of a
subspace containing its image. No choices of coordinates enter the
intertwining identity or the resulting endomorphism. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open scoped InnerProductSpace
variable {H X : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (T : H →ₗ[ℂ] H) (e : X →ₗᵢ[ℂ] H)
    (hr : LinearMap.range T ≤ LinearMap.range e.toLinearMap)

include hr in
theorem exists_restriction :
    ∃! A : X →ₗ[ℂ] X, ∀ x, T (e x) = e (A x) := by
  have hx (x : X) : ∃ y, e y = T (e x) := hr ⟨e x,rfl⟩
  choose a ha using hx
  let A : X →ₗ[ℂ] X :=
    { toFun := a
      map_add' := fun x y => e.injective (by rw [ha,map_add,map_add,map_add,ha,ha])
      map_smul' := fun c x => e.injective (by
        rw [ha,map_smul,map_smul,RingHom.id_apply,map_smul,ha]) }
  refine ⟨A,fun x => (ha x).symm,?_⟩
  intro B hB
  exact LinearMap.ext fun x => e.injective ((hB x).symm.trans (ha x).symm)

def rangeRestriction : X →ₗ[ℂ] X := (exists_restriction T e hr).choose

theorem rangeRestriction_action (x : X) :
    T (e x) = e (rangeRestriction T e hr x) :=
  (exists_restriction T e hr).choose_spec.1 x

theorem rangeRestriction_kill {V : Submodule ℂ H} (he : LinearMap.range e.toLinearMap = V)
    (hk : Vᗮ ≤ LinearMap.ker T) (w : H) (hw : ∀ x, ⟪e x,w⟫_ℂ = 0) : T w = 0 := by
  apply LinearMap.mem_ker.mp
  apply hk
  rw [Submodule.mem_orthogonal,← he]
  rintro _ ⟨x,rfl⟩
  exact hw x

end QuadraticTwists.Hilbert.Hecke
