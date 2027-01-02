import Manin.UnitaryWholeStableSpan
import Manin.UnitaryCongruenceTorsion

/-! Provisional A157. arXiv:2612.37749v1, §28, lines 6636–6667.
The subgroup span preserves the Lie algebra of the closure in the nonideal case.
In the complementary-ideal case the finite lattice action is trivial, so the span
preserves every line in the complement. The full action must move a line there,
since moving a vector by a scalar alone would not separate the linear span.

The application supplies the adjoint representation over the chosen field, the
closure dichotomy, the local basis comparison and the bounded generator sets.
The geometric realization, scalar extension and integral wedge estimates remain open. -/

namespace Manin

open Module Submodule
open scoped Matrix Pointwise

variable {F V G H R ι : Type*} [Field F] [AddCommGroup V] [Module F V]
  [Group G] [Group H] [Finite H] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Fintype ι] [DecidableEq ι]

/-- In the first case `W` is the Lie algebra of the closure. In the second it is
the complementary ideal, with the action of the subgroup factoring through a
finite group on the saturated local lattice. The coordinate comparison identifies
that action with the restriction of the given adjoint representation. -/
def UnitaryWholeClosureInputs (Ad : G →* (End F V)ˣ) (Γ : Subgroup G) (W : Submodule F V)
    (π : Γ →* H) (ρ : H →* Matrix ι ι R) (φ : R →+* F) (coord : W →ₗ[F] (ι → F)) : Prop :=
  ((∀ h : Γ, ∀ x ∈ W, (Ad h).val x ∈ W) ∧
    ∃ g : G, ∃ x ∈ W, (Ad g).val x ∉ W) ∨
  (∃ p : ℕ, p.Prime ∧ 2 < p ∧ Irreducible (p : R) ∧
    (∀ h i j, (ρ h - 1) i j ∈ IsLocalRing.maximalIdeal R) ∧
    Function.Injective coord ∧
    (∀ (h : Γ) (x : W), ∃ y : W, (Ad h).val x = y ∧
      coord y = ((ρ (π h)).map φ) *ᵥ coord x) ∧
    ∃ g : G, ∃ x : W, (Ad g).val x ∉ span F ({(x : V)} : Set V))

/-- Evaluation at a vector separates the full adjoint action from the span of
the subgroup operators in either closure case. -/
theorem unitary_whole_adjoint_span_omission (Ad : G →* (End F V)ˣ) (Γ : Subgroup G)
    (W : Submodule F V) (π : Γ →* H) (ρ : H →* Matrix ι ι R) (φ : R →+* F)
    (coord : W →ₗ[F] (ι → F)) (hclosure : UnitaryWholeClosureInputs Ad Γ W π ρ φ coord) :
    ∃ g : G, (Ad g).val ∉ span F (Set.range fun h : Γ ↦ (Ad h).val) := by
  have separate (U : Submodule F V) (x : V) (g : G)
      (hpres : ∀ h : Γ, (Ad h).val x ∈ U) (hmove : (Ad g).val x ∉ U) :
      (Ad g).val ∉ span F (Set.range fun h : Γ ↦ (Ad h).val) := by
    have hle : span F (Set.range fun h : Γ ↦ (Ad h).val) ≤
        U.comap (LinearMap.applyₗ (R := F) x) := by
      apply span_le.mpr
      rintro _ ⟨h, rfl⟩
      exact hpres h
    exact fun hg ↦ hmove (hle hg)
  rcases hclosure with ⟨hpres, g, x, hx, hmove⟩ | ⟨p, hp, hp₂, hπ, hρ, hinj, hcoord, g, x, hmove⟩
  · exact ⟨g, separate W x g (fun h ↦ hpres h x hx) hmove⟩
  · refine ⟨g, separate _ x g ?_ hmove⟩
    intro h
    obtain ⟨y, hy, hmat⟩ := hcoord h x
    rw [unitary_finite_lattice_action_eq_one hp hp₂ hπ ρ hρ,
      Matrix.map_one _ (map_zero φ) (map_one φ), Matrix.one_mulVec] at hmat
    rw [hy, hinj hmat]
    exact mem_span_singleton_self _

/-- The bounded generators lie in the subgroup span, and each insertion ratio
has a nonzero scalar multiple among the generators at its position. -/
def UnitaryWholeGeneratorInputs (Ad : G →* (End F V)ˣ) (Γ : Subgroup G)
    (B : ℕ → Set (End F V)) (ratios : ℕ → Set Γ) : Prop :=
  1 ∈ B 0 ∧
  (∀ k < finrank F (End F V), B k ⊆ B (k + 1)) ∧
  (∀ k < finrank F (End F V), B k * B k ⊆ B (k + 1)) ∧
  (∀ k, B k ⊆ span F (Set.range fun h : Γ ↦ (Ad h).val)) ∧
  ∀ k, ∀ h ∈ ratios k, ∃ c : F, c ≠ 0 ∧ c • (Ad h).val ∈ B k

/-- At a stable pair of positions the common span is a proper unital algebra.
The full right action fails to preserve it, while each bounded insertion ratio
at the larger position preserves it in both directions. -/
theorem unitary_whole_stable_proper_span [FiniteDimensional F V] [Nontrivial V]
    (Ad : G →* (End F V)ˣ) (Γ : Subgroup G) (W : Submodule F V)
    (π : Γ →* H) (ρ : H →* Matrix ι ι R) (φ : R →+* F) (coord : W →ₗ[F] (ι → F))
    (B : ℕ → Set (End F V)) (ratios : ℕ → Set Γ)
    (hclosure : UnitaryWholeClosureInputs Ad Γ W π ρ φ coord)
    (hgen : UnitaryWholeGeneratorInputs Ad Γ B ratios) :
    ∃ k < finrank F (End F V), let S := span F (B k)
      S = span F (B (k + 1)) ∧ 1 ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) ∧
        S ≠ ⊤ ∧
        (∃ g : G, (Ad g⁻¹).val ∉ S ∧ S.map (LinearMap.mulLeft F (Ad g⁻¹).val) ≠ S) ∧
        ∀ h ∈ ratios (k + 1), (Ad h).val ∈ S ∧ (Ad h⁻¹).val ∈ S ∧
          S.map (LinearMap.mulLeft F (Ad h).val) = S ∧
          S.map (LinearMap.mulLeft F (Ad h⁻¹).val) = S := by
  obtain ⟨hone, hnested, hprod, hsub, hratio⟩ := hgen
  obtain ⟨k, hk, heq, hidentity, hmul, hunit⟩ :=
    unitary_whole_stable_span (F := F) B hone hnested hprod
  obtain ⟨g, hg⟩ := unitary_whole_adjoint_span_omission Ad Γ W π ρ φ coord hclosure
  have hout : (Ad g).val ∉ span F (B k) := fun h ↦ hg (span_le.mpr (hsub k) h)
  refine ⟨k, hk, heq, hidentity, hmul, ?_, ⟨g⁻¹, by simpa only [inv_inv] using hout, ?_⟩, ?_⟩
  · intro h
    exact hout (by rw [h]; exact mem_top)
  · intro h
    have hm : (Ad g).val ∈ (span F (B k)).map (LinearMap.mulLeft F (Ad (g⁻¹)⁻¹).val) :=
      mem_map.mpr ⟨1, hidentity, by simp⟩
    rw [h] at hm
    exact hout hm
  · intro h hh
    simpa only [Subgroup.coe_inv, map_inv] using hunit (Ad h) (hratio _ h hh)

end Manin
