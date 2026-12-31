import Manin.TorusDiagonal
import Manin.TorusBoundary
import Mathlib.Algebra.Group.Action.Basic

/-! §8.1. The sum over the embeddings of one boundary field defines
an invariant cocharacter. The remaining arithmetic identity identifies
the boundary norm on the positive diagonal with its evaluation. -/

namespace Manin
open Multiplicative

variable (Γ : Type*) [Group Γ] {K M : Type*} [Fintype K] [MulAction Γ K]
    [AddCommGroup M] [DistribMulAction Γ M] (w : K → M →+ ℤ)
    (hw : ∀ (g : Γ) (k : K) (m : M), w (g • k) (g • m) = w k m)

include hw in
theorem torus_orbit_invariant (g : Γ) (m : M) :
    (∑ k, w k) (g • m) = (∑ k, w k) m := by
  change (AddMonoidHom.eval (g • m) : (M →+ ℤ) →+ ℤ) (∑ k, w k) =
    (AddMonoidHom.eval m : (M →+ ℤ) →+ ℤ) (∑ k, w k)
  rw [map_sum, map_sum]
  symm
  refine Fintype.sum_equiv (MulAction.toPerm g) _ _ fun k => ?_
  exact (hw g k m).symm

noncomputable def torusOrbitDual : ↥(torusInvariantDual Γ M) :=
  ⟨∑ k, w k, torus_orbit_invariant Γ w hw⟩

theorem torus_orbit_exp (F : Type*) [Field F] [NumberField F] {x : ℝ} (hx : 0 < x) :
    Real.exp (-(-((Module.finrank ℚ F : ℝ) * Real.log x)) / (Module.finrank ℚ F : ℝ)) = x := by
  have hd : (Module.finrank ℚ F : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (show 0 < Module.finrank ℚ F from Module.finrank_pos).ne'
  rw [neg_neg, mul_div_cancel_left₀ _ hd, Real.exp_log hx]

variable [Fintype Γ] {J : Type*} [Fintype J] (b : Basis J ℤ ↥(torusFixed Γ M))
    {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    (E : Multiplicative ↥(torusInvariantDual Γ M) →* (Multiplicative ℝ →ₜ* A))
    (c : J → Multiplicative ℝ →ₜ* A)
    (hc : ∀ i, c i = E (ofAdd (torusTraceDual Γ b i)))
    (ℓ : A →ₜ* Multiplicative (J → ℝ))
    (hσ : ∀ u, ℓ (torusSection (torusTraceScale Γ J) c u) = u)
    (χ : ℓ.toMonoidHom.ker →ₜ* Circle)
    {I : Type*} [DecidableEq I] {R : I → Type*}
    [∀ i, CommGroup (R i)] [∀ i, TopologicalSpace (R i)]
    (q : (∀ i, R i) →ₜ* A) (j : I) (arch : ℝ → R j)
    (F : Type*) [Field F] [NumberField F]

include hc in
theorem torus_boundary_orbit_character
    (hdiag : ∀ x : ℝ, 0 < x → torusBoundaryMap q j (arch x) =
      E (ofAdd (torusOrbitDual Γ w hw)) (ofAdd (-((Module.finrank ℚ F : ℝ) * Real.log x))))
    {x : ℝ} (hx : 0 < x) :
    torusBoundaryCharacter q ℓ (torusSection (torusTraceScale Γ J) c) hσ χ j (arch x) = 1 := by
  let σ := torusSection (torusTraceScale Γ J) c
  change torusExtend ℓ σ hσ χ (torusBoundaryMap q j (arch x)) = 1
  rw [hdiag x hx]
  exact torus_diagonal_character Γ b E c hc (torusExtend ℓ σ hσ χ)
    (torusExtend_section ℓ σ hσ χ) (∑ k, w k) (torus_orbit_invariant Γ w hw)
    (-((Module.finrank ℚ F : ℝ) * Real.log x))

include hc in
theorem torus_boundary_orbit_exp
    (hdiag : ∀ t : ℝ, torusBoundaryMap q j (arch (Real.exp (-t / (Module.finrank ℚ F : ℝ)))) =
      E (ofAdd (torusOrbitDual Γ w hw)) (ofAdd t))
    {x : ℝ} (hx : 0 < x) :
    torusBoundaryCharacter q ℓ (torusSection (torusTraceScale Γ J) c) hσ χ j (arch x) = 1 := by
  refine torus_boundary_orbit_character Γ w hw b E c hc ℓ hσ χ q j arch F ?_ hx
  intro y hy
  have h := hdiag (-((Module.finrank ℚ F : ℝ) * Real.log y))
  rwa [torus_orbit_exp F hy] at h

end Manin
