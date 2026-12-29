import HilbertSpectralTest
import HilbertLevelAverage
import Mathlib.LinearAlgebra.Multilinear.Basic

/-! §24. The finite invariant space as a sum of tensor products.

The decomposition, product inner products and factorization on pure
tensors are relative data, as in Knightly–Li §3.3 (7)–(8), Proposition
3.1 and Proposition 4.1. The operator on a local fixed space is the
integral of the actual test, restricted using its rank-one action.
We deduce the global lines and eigenvalues. No infinite local Hilbert
space is embedded into the finite invariant space. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Finset
open scoped Classical

/-- The actual integrated operator preserves the fixed space as soon
as the local shell vector belongs to it. -/
def fixedTest (D : TestDual) (h : ∀ σ, D.X σ) (B : SpectralTest D h)
    (L : Subgroup D.G) (σ : D.Ω) (hh : h σ ∈ invariantSpace D L σ)
    (v : invariantSpace D L σ) : invariantSpace D L σ :=
  ⟨∫ g, B.f g • D.ρ σ g v.val ∂D.μ, by
    rw [B.action]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hh)⟩

theorem fixed_projection (D : TestDual) (h : ∀ σ, D.X σ) (B : SpectralTest D h)
    (L : Subgroup D.G) (σ : D.Ω) (hh : h σ ∈ invariantSpace D L σ)
    (v : invariantSpace D L σ) :
    fixedTest D h B L σ hh v =
      ((B.A σ:ℂ) * inner (𝕜:=ℂ) (h σ) v.val) • (⟨h σ,hh⟩ : invariantSpace D L σ) := by
  apply Subtype.ext
  change (∫ g, B.f g • D.ρ σ g v.val ∂D.μ) = _ • h σ
  rw [B.action,mul_smul]

variable {W ι X : Type} [Fintype W] [NormedAddCommGroup X] [InnerProductSpace ℂ X]

/-- All tensors are taken on the fixed subspaces. The away-from-S
and infinity factors are lines, with product eigenvalue λ. -/
structure FixedTensor (D : W → TestDual) (h : ∀ w σ, (D w).X σ)
    (B : ∀ w, SpectralTest (D w) (h w)) (σ : ι → ∀ w, (D w).Ω)
    (l : Finset ι) (lam : ι → ℝ) (op : X →ₗ[ℂ] X) where
  level : ∀ w, Subgroup (D w).G
  fixed : ∀ i ∈ l, ∀ w, h w (σ i w) ∈ invariantSpace (D w) (level w) (σ i w)
  tensor : ∀ i ∈ l, MultilinearMap ℂ (fun w => ↥(invariantSpace (D w) (level w) (σ i w))) X
  pair : ∀ i hi u v,
    inner (𝕜:=ℂ) (tensor i hi u) (tensor i hi v) =
      ∏ w, inner (𝕜:=ℂ) (u w).val (v w).val
  orth : ∀ i hi j hj, i ≠ j → ∀ u v, inner (𝕜:=ℂ) (tensor i hi u) (tensor j hj v) = 0
  total : Submodule.span ℂ {x | ∃ i hi u, tensor i hi u = x} = ⊤
  factor : ∀ i hi u, op (tensor i hi u) =
    (lam i:ℂ) • tensor i hi (fun w =>
      fixedTest (D w) (h w) (B w) (level w) (σ i w) (fixed i hi w) (u w))

section Components
variable {D : W → TestDual} {h : ∀ w σ, (D w).X σ}
  {B : ∀ w, SpectralTest (D w) (h w)} {σ : ι → ∀ w, (D w).Ω}
  {l : Finset ι} {lam : ι → ℝ} {op : X →ₗ[ℂ] X}
  (T : FixedTensor D h B σ l lam op)

abbrev FixedTensor.Fixed (i : ι) (w : W) := ↥(invariantSpace (D w) (T.level w) (σ i w))

def FixedTensor.shell (i : ι) (hi : i ∈ l) (w : W) : T.Fixed i w := ⟨_,T.fixed i hi w⟩

def FixedTensor.line (i : ι) := if hi : i ∈ l then T.tensor i hi (T.shell i hi) else 0

theorem FixedTensor.line_eq (i : ι) (hi : i ∈ l) : T.line i = T.tensor i hi (T.shell i hi) :=
  dif_pos hi

theorem FixedTensor.orthonormal (hu : ∀ w s, ‖h w s‖ = 1)
    (i : ι) (hi : i ∈ l) (j : ι) (hj : j ∈ l) :
    inner (𝕜:=ℂ) (T.line i) (T.line j) = if i = j then 1 else 0 := by
  rw [T.line_eq i hi,T.line_eq j hj]
  by_cases he : i = j
  · subst j
    rw [if_pos rfl,T.pair]
    apply prod_eq_one
    intro w _
    change inner (𝕜:=ℂ) (h w (σ i w)) (h w (σ i w)) = 1
    simp [inner_self_eq_norm_sq_to_K,hu]
  rw [if_neg he]
  exact T.orth i hi j hj he _ _

theorem FixedTensor.pure_action (i : ι) (hi : i ∈ l) (u : ∀ w, T.Fixed i w) :
    op (T.tensor i hi u) = (↑((∏ w, (B w).A (σ i w)) * lam i):ℂ) •
      (inner (𝕜:=ℂ) (T.line i) (T.tensor i hi u) • T.line i) := by
  rw [T.factor,T.line_eq i hi,T.pair]
  simp_rw [fixed_projection]
  let c := fun w => ((B w).A (σ i w):ℂ) * inner (𝕜:=ℂ) (h w (σ i w)) (u w).val
  change (lam i:ℂ) • T.tensor i hi (fun w => c w • T.shell i hi w) = _
  rw [(T.tensor i hi).map_smul_univ c (T.shell i hi)]
  unfold c
  rw [prod_mul_distrib,
    Complex.ofReal_mul,Complex.ofReal_prod,smul_smul,smul_smul]
  rw [mul_left_comm,← mul_assoc]
  rfl

theorem FixedTensor.range_on_lines (y : X) : op y ∈ Submodule.span ℂ (T.line '' (l : Set ι)) := by
  have hy : y ∈ Submodule.span ℂ {x | ∃ i hi u, T.tensor i hi u = x} := by rw [T.total]; simp
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨i,hi,u,rfl⟩
    rw [T.pure_action]
    apply Submodule.smul_mem
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨i,hi,rfl⟩
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x z _ _ hx hz
    rw [map_add]
    exact Submodule.add_mem _ hx hz
  intro a x _ hx
  rw [map_smul]
  exact Submodule.smul_mem _ a hx

theorem FixedTensor.adjoint (hu : ∀ w s, ‖h w s‖ = 1) (i : ι) (hi : i ∈ l) (y : X) :
    inner (𝕜:=ℂ) (T.line i) (op y) =
      (↑((∏ w, (B w).A (σ i w)) * lam i):ℂ) * inner (𝕜:=ℂ) (T.line i) y := by
  have hy : y ∈ Submodule.span ℂ {x | ∃ j hj u, T.tensor j hj u = x} := by rw [T.total]; simp
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨j,hj,u,rfl⟩
    rw [T.pure_action,inner_smul_right,inner_smul_right,T.orthonormal hu i hi j hj]
    by_cases he : i = j
    · subst j
      rw [if_pos rfl,mul_one]
    rw [if_neg he,mul_zero,mul_zero,T.line_eq i hi,T.orth i hi j hj he,mul_zero]
  · simp
  · intro x z _ _ hx hz
    rw [map_add,inner_add_right,inner_add_right,hx,hz,mul_add]
  intro a x _ hx
  rw [map_smul,inner_smul_right,inner_smul_right,hx,mul_left_comm]

end Components
end QuadraticTwists.Hilbert.Hecke
