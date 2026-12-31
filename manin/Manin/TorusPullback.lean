import Manin.TorusSplit
import Mathlib.Analysis.Complex.Circle
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.GroupWithZero.Action.Units

/-! Lemma 8.2. Pullback along the boundary torus map. A reverse map
whose composite is a positive power kills the pullback kernel by that
power. Divisibility of the real section then permits restriction to the
norm-one quotient. -/

namespace Manin

open Additive Multiplicative

variable {A R : Type*} [CommGroup A] [TopologicalSpace A] [CommGroup R] [TopologicalSpace R]

/-- Pullback in additive notation for the evaluation diagram. -/
noncomputable def torusPullback (q : R →ₜ* A) :
    Additive (A →ₜ* Circle) →+ Additive (R →ₜ* Circle) where
  toFun χ := ofMul (χ.toMul.comp q)
  map_zero' := by
    apply toMul.injective
    exact ContinuousMonoidHom.ext fun _ => rfl
  map_add' _ _ := by
    apply toMul.injective
    exact ContinuousMonoidHom.ext fun _ => rfl

@[simp]
theorem torusPullback_apply (q : R →ₜ* A) (χ : Additive (A →ₜ* Circle)) (r : R) :
    (torusPullback q χ).toMul r = χ.toMul (q r) := rfl

theorem torusPullback_mem_ker (q : R →ₜ* A) (χ : Additive (A →ₜ* Circle)) :
    χ ∈ (torusPullback q).ker ↔ ∀ r, χ.toMul (q r) = 1 := by
  constructor
  · intro h r
    have hq : χ.toMul.comp q = 1 :=
      congrArg toMul (show torusPullback q χ = 0 from h)
    exact DFunLike.congr_fun hq r
  · intro h
    change torusPullback q χ = 0
    apply toMul.injective
    exact ContinuousMonoidHom.ext h

variable (q : R →ₜ* A) (v : A →ₜ* R) {n : ℕ} (hv : ∀ a, q (v a) = a ^ n) (hn : 0 < n)

include hv in
theorem torusPullback_pow (χ : (torusPullback q).ker) (a : A) :
    χ.val.toMul a ^ n = 1 := by
  rw [← map_pow, ← hv]
  exact (torusPullback_mem_ker q χ.val).mp χ.property (v a)

include hv in
theorem torusPullback_killed (χ : (torusPullback q).ker) : n • χ.val = 0 := by
  apply toMul.injective
  rw [toMul_nsmul, toMul_zero]
  apply ContinuousMonoidHom.ext
  intro a
  let ev : (A →ₜ* Circle) →* Circle :=
    { toFun := fun ψ => ψ a
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  change ev (χ.val.toMul ^ n) = 1
  rw [map_pow]
  exact torusPullback_pow q v hv χ a

variable {L : Type*} [AddCommGroup L] [TopologicalSpace L]

include hv hn in
theorem torusPullback_section [Module ℝ L] (σ : Multiplicative L →ₜ* A)
    (χ : (torusPullback q).ker) (z : Multiplicative L) :
    χ.val.toMul (σ z) = 1 := by
  let y := ofAdd ((n : ℝ)⁻¹ • z.toAdd)
  have hy : y ^ n = z := by
    apply toAdd.injective
    rw [toAdd_pow, ← Nat.cast_smul_eq_nsmul ℝ]
    exact smul_inv_smul₀ (Nat.cast_ne_zero.mpr hn.ne' : (n : ℝ) ≠ 0) z.toAdd
  rw [← hy, map_pow, map_pow]
  exact torusPullback_pow q v hv χ (σ y)

variable (ℓ : A →ₜ* Multiplicative L) (σ : Multiplicative L →ₜ* A)
    (hσ : ∀ u, ℓ (σ u) = u)

/-- Restriction along the kernel inclusion. -/
noncomputable def torusRestrict :
    Additive (A →ₜ* Circle) →+ Additive (ℓ.toMonoidHom.ker →ₜ* Circle) :=
  torusPullback (⟨ℓ.toMonoidHom.ker.subtype, continuous_subtype_val⟩ :
    ℓ.toMonoidHom.ker →ₜ* A)

@[simp]
theorem torusRestrict_apply (χ : Additive (A →ₜ* Circle)) (c : ℓ.toMonoidHom.ker) :
    (torusRestrict ℓ χ).toMul c = χ.toMul c.val := rfl

variable [IsTopologicalGroup A]

/-- Extension by one on the logarithmic section, as an additive map. -/
noncomputable def torusAddExtend :
    Additive (ℓ.toMonoidHom.ker →ₜ* Circle) →+ Additive (A →ₜ* Circle) where
  toFun χ := ofMul (torusExtend ℓ σ hσ χ.toMul)
  map_zero' := by
    apply toMul.injective
    exact ContinuousMonoidHom.ext fun _ => rfl
  map_add' _ _ := by
    apply toMul.injective
    exact ContinuousMonoidHom.ext fun _ => rfl

@[simp]
theorem torusAddExtend_apply (χ : Additive (ℓ.toMonoidHom.ker →ₜ* Circle)) :
    (torusAddExtend ℓ σ hσ χ).toMul = torusExtend ℓ σ hσ χ.toMul := rfl

@[simp]
theorem torusRestrict_extend (χ : Additive (ℓ.toMonoidHom.ker →ₜ* Circle)) :
    torusRestrict ℓ (torusAddExtend ℓ σ hσ χ) = χ := by
  apply toMul.injective
  exact ContinuousMonoidHom.ext (torusExtend_kernel ℓ σ hσ χ.toMul)

include hv hn in
theorem torusExtend_restrict_pullback [Module ℝ L] (χ : (torusPullback q).ker) :
    torusAddExtend ℓ σ hσ (torusRestrict ℓ χ.val) = χ.val := by
  apply toMul.injective
  exact (torusExtend_unique ℓ σ hσ (torusRestrict ℓ χ.val).toMul χ.val.toMul
    (fun _ => rfl) (torusPullback_section q v hv hn σ χ)).symm

/-- Restricting the full pullback kernel to the norm-one quotient
is an additive equivalence with the character group in Lemma 8.2. -/
noncomputable def torusPullbackKernelEquiv [Module ℝ L] :
    (torusPullback q).ker ≃+ ((torusPullback q).comp (torusAddExtend ℓ σ hσ)).ker where
  toFun χ := ⟨torusRestrict ℓ χ.val, by
    change torusPullback q (torusAddExtend ℓ σ hσ (torusRestrict ℓ χ.val)) = 0
    rw [torusExtend_restrict_pullback q v hv hn ℓ σ hσ χ]
    exact χ.property⟩
  invFun ψ := ⟨torusAddExtend ℓ σ hσ ψ.val, ψ.property⟩
  left_inv χ := Subtype.ext (torusExtend_restrict_pullback q v hv hn ℓ σ hσ χ)
  right_inv ψ := Subtype.ext (torusRestrict_extend ℓ σ hσ ψ.val)
  map_add' χ ψ := Subtype.ext (map_add (torusRestrict ℓ) χ.val ψ.val)

@[simp]
theorem torusPullbackKernelEquiv_apply [Module ℝ L] (χ : (torusPullback q).ker) :
    (torusPullbackKernelEquiv q v hv hn ℓ σ hσ χ).val = torusRestrict ℓ χ.val := rfl

@[simp]
theorem torusPullbackKernelEquiv_symm [Module ℝ L]
    (χ : ((torusPullback q).comp (torusAddExtend ℓ σ hσ)).ker) :
    ((torusPullbackKernelEquiv q v hv hn ℓ σ hσ).symm χ).val =
      torusAddExtend ℓ σ hσ χ.val := rfl

end Manin
