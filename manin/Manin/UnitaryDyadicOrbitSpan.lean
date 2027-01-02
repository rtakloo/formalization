import Mathlib.Algebra.Polynomial.ofFn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Lie.Semisimple.Basic

/-! Provisional A203, §29 (v1 lines 6855–6866). Finite-field
interpolation for vector-valued root-action polynomials. Below the field
size, all vector coefficients are determined by the values. The actual
split Lie algebra, its root actions and the comparison with the geometric
congruence layer remain separate inputs. -/

namespace Manin

open Polynomial Finset

section Interpolation

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]

/-- A vector polynomial of degree below the size of the field, vanishing
at every parameter, has zero coefficients. This is the interpolation step
needed to recover the first differential of a root action from its orbit. -/
theorem unitary_vector_polynomial_coeff_zero (n : ℕ) (hn : 0 < n)
    (hcard : n ≤ Fintype.card K) (c : Fin n → V)
    (hzero : ∀ t : K, ∑ i : Fin n, (t ^ (i : ℕ)) • c i = 0) :
    ∀ i : Fin n, c i = 0 := by
  classical
  intro i
  apply (Module.forall_dual_apply_eq_zero_iff K (c i)).mp
  intro φ
  let p : K[X] := Polynomial.ofFn n (fun j : Fin n ↦ φ (c j))
  have heval (t : K) : p.eval t = 0 := by
    rw [show p = ∑ j : Fin n, Polynomial.monomial (j : ℕ) (φ (c j)) by
      exact Polynomial.ofFn_eq_sum_monomial _]
    simp only [Polynomial.eval_finset_sum, Polynomial.eval_monomial]
    have hmap := congrArg φ (hzero t)
    simp only [map_sum, map_smul, map_zero] at hmap
    simpa [mul_comm] using hmap
  have hp : p = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
      (f := id) Function.injective_id heval
      ((Polynomial.ofFn_natDegree_lt hn (fun j : Fin n ↦ φ (c j))).trans_le hcard)
  have hcoeff := congrArg (fun z : K[X] ↦ z.coeff (i : ℕ)) hp
  simpa [p] using hcoeff

/-- If every value of a short vector polynomial lies in a subspace, so
does each coefficient. Apply the vanishing theorem in the quotient. -/
theorem unitary_vector_polynomial_coeff_mem (W : Submodule K V)
    (n : ℕ) (hn : 0 < n) (hcard : n ≤ Fintype.card K)
    (c : Fin n → V)
    (hvalues : ∀ t : K, ∑ i : Fin n, (t ^ (i : ℕ)) • c i ∈ W) :
    ∀ i : Fin n, c i ∈ W := by
  have hzero (t : K) :
      ∑ i : Fin n, (t ^ (i : ℕ)) • ((Submodule.mkQ W) (c i)) = 0 := by
    simp_rw [← map_smul]
    rw [← map_sum]
    exact (Submodule.Quotient.mk_eq_zero W).mpr (hvalues t)
  intro i
  exact (Submodule.Quotient.mk_eq_zero W).mp
    (unitary_vector_polynomial_coeff_zero n hn hcard
      (fun j ↦ (Submodule.mkQ W) (c j)) hzero i)

end Interpolation

/-- The span of a nonzero root-action orbit is the whole simple Lie
algebra. The polynomial action and its first bracket coefficient are
explicit inputs; the coefficient extraction follows from the preceding
finite-field interpolation theorem. -/
theorem unitary_root_orbit_span
    {K V : Type*} [Field K] [Fintype K]
    [LieRing V] [LieAlgebra K V] [LieAlgebra.IsSimple K V]
    {I : Type*} (root : I → V) (ρ : I → K → V →ₗ[K] V)
    (orbit : Set V) (ξ : V) (hξ : ξ ∈ orbit) (hξ0 : ξ ≠ 0)
    (hstable : ∀ i t w, w ∈ orbit → ρ i t w ∈ orbit)
    (hroots : Submodule.span K (Set.range root) = ⊤)
    (n : ℕ) (hn : 1 < n) (hcard : n ≤ Fintype.card K)
    (hpoly : ∀ i w, w ∈ Submodule.span K orbit →
      ∃ c : Fin n → V,
        (∀ t : K, ρ i t w = ∑ j : Fin n, (t ^ (j : ℕ)) • c j) ∧
        c ⟨1, hn⟩ = ⁅root i, w⁆) :
    Submodule.span K orbit = ⊤ := by
  let W := Submodule.span K orbit
  have hpreserve (i : I) (t : K) (w : V) (hw : w ∈ W) : ρ i t w ∈ W := by
    refine Submodule.span_induction (p := fun w _ ↦ ρ i t w ∈ W) ?_ ?_ ?_ ?_ hw
    · intro x hx
      exact Submodule.subset_span (hstable i t x hx)
    · simp
    · intro x y _ _ hx hy
      simpa using W.add_mem hx hy
    · intro a x _ hx
      simpa using W.smul_mem a hx
  have hrootbracket (i : I) (w : V) (hw : w ∈ W) : ⁅root i, w⁆ ∈ W := by
    obtain ⟨c, hc, hfirst⟩ := hpoly i w hw
    rw [← hfirst]
    apply unitary_vector_polynomial_coeff_mem W n (lt_trans Nat.zero_lt_one hn) hcard c
    intro t
    rw [← hc t]
    exact hpreserve i t w hw
  have hbracket (x w : V) (hw : w ∈ W) : ⁅x, w⁆ ∈ W := by
    have hx : x ∈ Submodule.span K (Set.range root) := by
      rw [hroots]
      trivial
    refine Submodule.span_induction (p := fun x _ ↦ ⁅x, w⁆ ∈ W)
      ?_ ?_ ?_ ?_ hx
    · rintro x ⟨i, rfl⟩
      exact hrootbracket i w hw
    · simp
    · intro a b _ _ ha hb
      rw [add_lie]
      exact W.add_mem ha hb
    · intro a x _ hx
      rw [smul_lie]
      exact W.smul_mem a hx
  let J : LieIdeal K V := { W with lie_mem := fun {x y} hy ↦ hbracket x y hy }
  have hJ : J ≠ ⊥ := by
    intro heq
    have hmem : ξ ∈ J := Submodule.subset_span hξ
    rw [heq] at hmem
    exact hξ0 (by simpa using hmem)
  have htop : J = ⊤ := (LieAlgebra.IsSimple.eq_bot_or_eq_top J).resolve_left hJ
  apply Submodule.eq_top_iff'.mpr
  intro x
  have hx : x ∈ J := by rw [htop]; trivial
  exact hx

end Manin
