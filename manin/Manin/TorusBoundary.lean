import Manin.TorusPullback
import Mathlib.Algebra.BigOperators.Pi

/-! Lemma 8.2. A character extended from the norm-one torus has
trivial pullback to the boundary torus exactly when all its individual
boundary characters are trivial. -/

namespace Manin

variable {J A : Type*} [DecidableEq J] {R : J → Type*}
    [∀ j, CommGroup (R j)] [∀ j, TopologicalSpace (R j)]
    [CommGroup A] [TopologicalSpace A] (q : (∀ j, R j) →ₜ* A)

/-- The individual boundary map obtained by inclusion of one factor. -/
noncomputable def torusBoundaryMap (j : J) : R j →ₜ* A :=
  q.comp ⟨MonoidHom.mulSingle R j, continuous_mulSingle j⟩

@[simp]
theorem torusBoundaryMap_apply (j : J) (x : R j) :
    torusBoundaryMap q j x = q (Pi.mulSingle j x) := rfl

variable [IsTopologicalGroup A] {L : Type*} [AddCommGroup L] [TopologicalSpace L]
    (ℓ : A →ₜ* Multiplicative L) (σ : Multiplicative L →ₜ* A)
    (hσ : ∀ u, ℓ (σ u) = u)

/-- The circle-valued character on a single boundary factor. -/
noncomputable def torusBoundaryCharacter (χ : ℓ.toMonoidHom.ker →ₜ* Circle)
    (j : J) : R j →ₜ* Circle :=
  (torusExtend ℓ σ hσ χ).comp (torusBoundaryMap q j)

@[simp]
theorem torusBoundaryCharacter_apply (χ : ℓ.toMonoidHom.ker →ₜ* Circle)
    (j : J) (x : R j) :
    torusBoundaryCharacter q ℓ σ hσ χ j x = torusExtend ℓ σ hσ χ (q (Pi.mulSingle j x)) := rfl

theorem torusBoundaryCharacter_diagonal (χ : ℓ.toMonoidHom.ker →ₜ* Circle)
    (j : J) {P : Type*} (arch : P → R j)
    (hd : ∀ t, q (Pi.mulSingle j (arch t)) ∈ Set.range σ) (t : P) :
    torusBoundaryCharacter q ℓ σ hσ χ j (arch t) = 1 :=
  torusExtend_on_diagonal ℓ σ hσ χ (torusBoundaryMap q j) arch hd t

theorem torusBoundary_prod [Fintype J] (χ : ℓ.toMonoidHom.ker →ₜ* Circle) (x : ∀ j, R j) :
    torusExtend ℓ σ hσ χ (q x) = ∏ j, torusBoundaryCharacter q ℓ σ hσ χ j (x j) := by
  conv_lhs => rw [← Finset.univ_prod_mulSingle x, map_prod, map_prod]
  rfl

theorem torusBoundary_mem_ker [Finite J] (χ : Additive (ℓ.toMonoidHom.ker →ₜ* Circle)) :
    χ ∈ ((torusPullback q).comp (torusAddExtend ℓ σ hσ)).ker ↔
      ∀ (j : J) (x : R j), torusExtend ℓ σ hσ χ.toMul (q (Pi.mulSingle j x)) = 1 := by
  change torusAddExtend ℓ σ hσ χ ∈ (torusPullback q).ker ↔ _
  rw [torusPullback_mem_ker, torusAddExtend_apply]
  constructor
  · exact fun h j x => h (Pi.mulSingle j x)
  · intro h x
    letI := Fintype.ofFinite J
    rw [torusBoundary_prod]
    exact Finset.prod_eq_one fun j _ => h j (x j)

theorem torusBoundary_mem_ker_iff [Finite J] (χ : Additive (ℓ.toMonoidHom.ker →ₜ* Circle)) :
    χ ∈ ((torusPullback q).comp (torusAddExtend ℓ σ hσ)).ker ↔
      ∀ j, torusBoundaryCharacter q ℓ σ hσ χ.toMul j = 1 := by
  rw [torusBoundary_mem_ker]
  exact ⟨fun h j => ContinuousMonoidHom.ext (h j), fun h j x => DFunLike.congr_fun (h j) x⟩

end Manin
