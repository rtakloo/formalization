import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Manin.UnitaryDyadicConvolution
import Manin.UnitaryGowersTriple
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! External A209 draft. A commuting right action preserves each
eigenspace of an operator. This is the algebraic step needed to turn a
minimum dimension for nontrivial constituents into singular-value
multiplicity. The Hilbert-space spectral and representation decomposition
steps are not claimed here. -/

namespace Manin

open LinearMap

variable {ι V : Type} [AddCommGroup V] [Module ℂ V]

/-- Eigenspaces of an endomorphism commuting with a family of linear
right translations are stable under that family. -/
theorem unitary_commuting_eigenspace_stable
    (T : Module.End ℂ V) (right : ι → Module.End ℂ V)
    (hcomm : ∀ a, T.comp (right a) = (right a).comp T)
    (z : ℂ) (a : ι) (v : V)
    (hv : v ∈ T.eigenspace z) :
    right a v ∈ T.eigenspace z := by
  rw [Module.End.mem_eigenspace_iff] at hv ⊢
  have heq := congrArg (fun F : Module.End ℂ V => F v) (hcomm a)
  simpa [LinearMap.comp_apply, hv, map_smul] using heq

/-- A minimum dimension bound on nonzero stable subspaces applies to
every nonzero eigenspace of an operator commuting with the action. -/
theorem unitary_commuting_eigenspace_finrank_lower
    [Module.Finite ℂ V]
    (T : Module.End ℂ V) (right : ι → Module.End ℂ V)
    (hcomm : ∀ a, T.comp (right a) = (right a).comp T)
    (D : ℕ)
    (hmin : ∀ W : Submodule ℂ V, W ≠ ⊥ →
      (∀ a v, v ∈ W → right a v ∈ W) → D ≤ Module.finrank ℂ W)
    (z : ℂ) (hne : T.eigenspace z ≠ ⊥) :
    D ≤ Module.finrank ℂ (T.eigenspace z) := by
  apply hmin (T.eigenspace z) hne
  intro a v hv
  exact unitary_commuting_eigenspace_stable T right hcomm z a v hv

open Finset
open scoped Classical InnerProductSpace

/-- In a finite orthonormal eigenbasis, the sum of squared eigenvalues
controls every nonzero eigenvalue when that eigenvalue occurs at least
`D` times. This is the trace-to-top-eigenvalue step for `T*T`. -/
theorem unitary_diagonal_eigen_square_le_trace
    {N D : ℕ} (eig : Fin N → ℝ)
    (hmult : ∀ i : Fin N, eig i ≠ 0 →
      D ≤ (Finset.univ.filter (fun j => eig j = eig i)).card)
    (i : Fin N) :
    (D : ℝ) * eig i ^ 2 ≤ ∑ j : Fin N, eig j ^ 2 := by
  by_cases hi : eig i = 0
  · simp [hi, sum_nonneg (fun j _ => sq_nonneg (eig j))]
  let s : Finset (Fin N) := Finset.univ.filter (fun j => eig j = eig i)
  have hs : (∑ j ∈ s, eig j ^ 2) = (s.card : ℝ) * eig i ^ 2 := by
    calc
      _ = ∑ _j ∈ s, eig i ^ 2 := by
        apply sum_congr rfl
        intro j hj
        rw [(Finset.mem_filter.mp hj).2]
      _ = _ := by simp
  have hcard : (D : ℝ) ≤ s.card := by exact_mod_cast hmult i hi
  calc
    (D : ℝ) * eig i ^ 2 ≤ (s.card : ℝ) * eig i ^ 2 :=
      mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ = ∑ j ∈ s, eig j ^ 2 := hs.symm
    _ ≤ ∑ j : Fin N, eig j ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        exact Finset.mem_univ j
      · intro j hj hnot
        exact sq_nonneg _

/-- Squared operator bound for a self-adjoint diagonal operator, with
eigenvalue multiplicity at least `D` and its HS-square trace supplied by
the eigenvalues. No operator-norm estimate is assumed. -/
theorem unitary_diagonal_hs_operator_square
    {N D : ℕ} (eig v : Fin N → ℝ) (hD : 0 < D)
    (hmult : ∀ i : Fin N, eig i ≠ 0 →
      D ≤ (Finset.univ.filter (fun j => eig j = eig i)).card) :
    ∑ i : Fin N, (eig i * v i) ^ 2 ≤
      ((∑ j : Fin N, eig j ^ 2) / (D : ℝ)) *
        ∑ i : Fin N, v i ^ 2 := by
  have hDreal : (0 : ℝ) < D := by exact_mod_cast hD
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have heig := unitary_diagonal_eigen_square_le_trace eig hmult i
  have hdiv : eig i ^ 2 ≤ (∑ j : Fin N, eig j ^ 2) / (D : ℝ) :=
    (le_div_iff₀ hDreal).mpr (by nlinarith [heig])
  calc
    (eig i * v i) ^ 2 = eig i ^ 2 * v i ^ 2 := by ring
    _ ≤ ((∑ j : Fin N, eig j ^ 2) / (D : ℝ)) * v i ^ 2 :=
      mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)

/-- A finite-dimensional self-adjoint operator written in an orthonormal
eigenbasis obeys the HS operator bound once each nonzero eigenspace has
dimension at least `D`. The diagonalization and trace comparison are
separate explicit inputs; no operator bound is assumed. -/
theorem unitary_selfadjoint_eigenbasis_hs_operator_square
    {N D : ℕ} (T : Module.End ℝ (Fin N → ℝ))
    (eig : Fin N → ℝ) (S : ℝ) (hD : 0 < D)
    (hdiag : ∀ (v : Fin N → ℝ) (i : Fin N), T v i = eig i * v i)
    (hmult : ∀ i : Fin N, eig i ≠ 0 →
      D ≤ (Finset.univ.filter (fun j => eig j = eig i)).card)
    (htrace : (∑ i : Fin N, eig i ^ 2) ≤ S)
    (v : Fin N → ℝ) :
    ∑ i : Fin N, T v i ^ 2 ≤ (S / (D : ℝ)) *
      ∑ i : Fin N, v i ^ 2 := by
  have hDreal : (0 : ℝ) < D := by exact_mod_cast hD
  simp_rw [hdiag]
  calc
    (∑ i : Fin N, (eig i * v i) ^ 2) ≤
        ((∑ i : Fin N, eig i ^ 2) / (D : ℝ)) *
          ∑ i : Fin N, v i ^ 2 :=
      unitary_diagonal_hs_operator_square eig v hD hmult
    _ ≤ (S / (D : ℝ)) * ∑ i : Fin N, v i ^ 2 := by
      apply mul_le_mul_of_nonneg_right
      · exact (div_le_div_iff_of_pos_right hDreal).mpr htrace
      · exact sum_nonneg (fun i _ => sq_nonneg _)

variable {G : Type} [Group G] [Fintype G]

/-- Adjointness in finite counting measure: the adjoint of ordered left
convolution by `f` is left convolution by the inverted kernel. -/
theorem unitary_left_convolution_adjoint_sum
    (f g h : G → ℝ) :
    (∑ x : G, unitaryFiniteConvolution f g x * h x) =
      ∑ x : G, g x *
        unitaryFiniteConvolution (fun y => f y⁻¹) h x := by
  have hshift (y : G) :
      (∑ x : G, g (y⁻¹ * x) * h x) =
        ∑ x : G, g x * h (y * x) := by
    simpa using
      (Equiv.sum_comp (Equiv.mulLeft y)
        (fun x : G => g (y⁻¹ * x) * h x)).symm
  calc
    (∑ x : G, unitaryFiniteConvolution f g x * h x) =
        ∑ y : G, f y * ∑ x : G, g (y⁻¹ * x) * h x := by
          simp only [unitaryFiniteConvolution, sum_mul, mul_assoc]
          rw [sum_comm]
          simp_rw [← mul_sum]
    _ = ∑ y : G, f y * ∑ x : G, g x * h (y * x) := by
          simp_rw [hshift]
    _ = ∑ x : G, g x * ∑ y : G, f y * h (y * x) := by
          simp_rw [mul_sum]
          rw [sum_comm]
          apply sum_congr rfl
          intro x hx
          apply sum_congr rfl
          intro y hy
          ring
    _ = ∑ x : G, g x *
        unitaryFiniteConvolution (fun y => f y⁻¹) h x := by
          apply sum_congr rfl
          intro x hx
          congr 1
          unfold unitaryFiniteConvolution
          simpa [mul_assoc] using
            (Equiv.sum_comp (Equiv.inv G)
              (fun y : G => f y⁻¹ * h (y⁻¹ * x)))

/-- The Gram operator `L_f* L_f` is self-adjoint for counting measure.
The adjoint kernel is `y ↦ f(y⁻¹)`; multiplication order is unchanged. -/
theorem unitary_left_convolution_gram_symmetric
    (f g h : G → ℝ) :
    (∑ x : G,
      unitaryFiniteConvolution (fun y => f y⁻¹)
        (unitaryFiniteConvolution f g) x * h x) =
      ∑ x : G, g x *
        unitaryFiniteConvolution (fun y => f y⁻¹)
          (unitaryFiniteConvolution f h) x := by
  calc
    _ = ∑ x : G, unitaryFiniteConvolution f g x *
          unitaryFiniteConvolution f h x := by
          simpa using unitary_left_convolution_adjoint_sum
            (fun y => f y⁻¹) (unitaryFiniteConvolution f g) h
    _ = ∑ x : G, unitaryFiniteConvolution f h x *
          unitaryFiniteConvolution f g x := by
          apply sum_congr rfl
          intro x hx
          ring
    _ = _ := by
          simpa [mul_comm] using
            (unitary_left_convolution_adjoint_sum
              (fun y => f y⁻¹) (unitaryFiniteConvolution f h) g).symm

/-- Positivity of the same Gram operator, with its quadratic form
identified as the squared counting norm of left convolution. -/
theorem unitary_left_convolution_gram_nonneg
    (f g : G → ℝ) :
    0 ≤ ∑ x : G,
      unitaryFiniteConvolution (fun y => f y⁻¹)
        (unitaryFiniteConvolution f g) x * g x := by
  rw [unitary_left_convolution_adjoint_sum]
  simpa [pow_two] using
    (Finset.sum_nonneg (s := Finset.univ)
      (fun x (_ : x ∈ Finset.univ) =>
        sq_nonneg (unitaryFiniteConvolution f g x)))

/-- The trace of `L_f* L_f` in the point-mass orthonormal basis is exactly
the HS square already computed for A208's linear convolution operator. -/
theorem unitary_left_convolution_gram_trace (f : G → ℝ) :
    (∑ y : G, unitaryFiniteConvolution (fun z => f z⁻¹)
      (unitaryFiniteConvolution f (Pi.single y (1 : ℝ))) y) =
        (Fintype.card G : ℝ) * ∑ z : G, f z ^ 2 := by
  have hdiag (y : G) :
      unitaryFiniteConvolution (fun z => f z⁻¹)
        (unitaryFiniteConvolution f (Pi.single y (1 : ℝ))) y =
          ∑ x : G,
            unitaryFiniteConvolution f (Pi.single y (1 : ℝ)) x ^ 2 := by
    have h := unitary_left_convolution_adjoint_sum
      (fun z => f z⁻¹)
      (unitaryFiniteConvolution f (Pi.single y (1 : ℝ)))
      (Pi.single y (1 : ℝ))
    simp only [inv_inv] at h
    simpa [Pi.single_apply, pow_two] using h
  simp_rw [hdiag]
  rw [sum_comm]
  simpa only [unitaryLeftConvolutionLinear] using
    unitary_left_convolution_linear_hs_square f

/-- The actual finite-dimensional Gram endomorphism `L_f* L_f`. -/
noncomputable def unitaryGramLinear (f : G → ℝ) :
    Module.End ℝ (G → ℝ) :=
  (unitaryLeftConvolutionLinear (fun z => f z⁻¹)).comp
    (unitaryLeftConvolutionLinear f)

theorem unitary_gram_linear_pointmass_trace (f : G → ℝ) :
    (∑ y : G, unitaryGramLinear f (Pi.single y (1 : ℝ)) y) =
      (Fintype.card G : ℝ) * ∑ z : G, f z ^ 2 := by
  simpa only [unitaryGramLinear, LinearMap.comp_apply,
    unitaryLeftConvolutionLinear] using
    unitary_left_convolution_gram_trace f

/-- Basis-independent trace written as diagonal coefficients in an
arbitrary finite basis. -/
theorem unitary_trace_eq_basis_diagonal
    {I W : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup W] [Module ℝ W]
    (b : Basis I ℝ W) (T : Module.End ℝ W) :
    LinearMap.trace ℝ W T =
      ∑ i : I, (b.repr (T (b i))) i := by
  rw [LinearMap.trace_eq_matrix_trace ℝ b T]
  simp [Matrix.trace, LinearMap.toMatrix_apply]

/-- In an eigenbasis the same trace is the sum of eigenvalues. -/
theorem unitary_trace_eq_eigenvalue_sum
    {I W : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup W] [Module ℝ W]
    (b : Basis I ℝ W) (T : Module.End ℝ W)
    (eig : I → ℝ) (heig : ∀ i, T (b i) = eig i • b i) :
    LinearMap.trace ℝ W T = ∑ i : I, eig i := by
  rw [unitary_trace_eq_basis_diagonal b T]
  apply sum_congr rfl
  intro i hi
  rw [heig, map_smul, Basis.repr_self]
  simp

/-- The abstract linear-map trace of the real Gram operator equals the
point-mass HS square. Basis independence will transfer this to any
orthonormal eigenbasis. -/
theorem unitary_gram_linear_trace (f : G → ℝ) :
    LinearMap.trace ℝ (G → ℝ) (unitaryGramLinear f) =
      (Fintype.card G : ℝ) * ∑ z : G, f z ^ 2 := by
  rw [unitary_trace_eq_basis_diagonal (Pi.basisFun ℝ G)]
  simpa only [Pi.basisFun_apply, Pi.basisFun_repr] using
    unitary_gram_linear_pointmass_trace f

/-- Trace invariance from the point-mass basis to any chosen real
eigenbasis of the Gram operator. Orthogonality is needed when converting
the diagonal eigenvalue bound into an L² operator bound, but not here. -/
theorem unitary_gram_eigenbasis_trace
    {I : Type} [Fintype I] [DecidableEq I]
    (f : G → ℝ) (b : Basis I ℝ (G → ℝ)) (eig : I → ℝ)
    (heig : ∀ i, unitaryGramLinear f (b i) = eig i • b i) :
    (∑ i : I, eig i) =
      (Fintype.card G : ℝ) * ∑ z : G, f z ^ 2 := by
  rw [← unitary_trace_eq_eigenvalue_sum b (unitaryGramLinear f) eig heig]
  exact unitary_gram_linear_trace f

/-- The trace bound for a positive Gram eigenvalue uses the eigenvalue
itself, rather than its square. -/
theorem unitary_positive_eigen_le_trace
    {N D : ℕ} (eig : Fin N → ℝ)
    (hpos : ∀ i, 0 ≤ eig i)
    (i : Fin N)
    (hmult : 0 < eig i →
      D ≤ (Finset.univ.filter (fun j => eig j = eig i)).card) :
    (D : ℝ) * eig i ≤ ∑ j : Fin N, eig j := by
  by_cases hi : eig i = 0
  · simp [hi, sum_nonneg (fun j _ => hpos j)]
  have hi' : 0 < eig i := lt_of_le_of_ne (hpos i) (Ne.symm hi)
  let s : Finset (Fin N) := Finset.univ.filter (fun j => eig j = eig i)
  have hs : (∑ j ∈ s, eig j) = (s.card : ℝ) * eig i := by
    calc
      _ = ∑ _j ∈ s, eig i := by
        apply sum_congr rfl
        intro j hj
        rw [(Finset.mem_filter.mp hj).2]
      _ = _ := by simp
  have hcard : (D : ℝ) ≤ s.card := by exact_mod_cast hmult hi'
  calc
    (D : ℝ) * eig i ≤ (s.card : ℝ) * eig i :=
      mul_le_mul_of_nonneg_right hcard (hpos i)
    _ = ∑ j ∈ s, eig j := hs.symm
    _ ≤ ∑ j : Fin N, eig j := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        exact Finset.mem_univ j
      · intro j hj hnot
        exact hpos j

/-- In an orthonormal eigenbasis of a positive Gram operator, multiplicity
at least `D` bounds every quadratic form by trace divided by `D`. -/
theorem unitary_positive_diagonal_trace_operator_square
    {N D : ℕ} (eig v : Fin N → ℝ) (hD : 0 < D)
    (hpos : ∀ i, 0 ≤ eig i)
    (hmult : ∀ i, 0 < eig i →
      D ≤ (Finset.univ.filter (fun j => eig j = eig i)).card) :
    ∑ i : Fin N, eig i * v i ^ 2 ≤
      ((∑ j : Fin N, eig j) / (D : ℝ)) *
        ∑ i : Fin N, v i ^ 2 := by
  have hDreal : (0 : ℝ) < D := by exact_mod_cast hD
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have heig := unitary_positive_eigen_le_trace eig hpos i (hmult i)
  have hdiv : eig i ≤ (∑ j : Fin N, eig j) / (D : ℝ) :=
    (le_div_iff₀ hDreal).mpr (by nlinarith [heig])
  exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)

/-- The same trace bound restricted to coordinates belonging to an
invariant kernel summand. Coefficients outside that summand vanish; no
multiplicity claim is made for those eigenvalues. -/
theorem unitary_positive_diagonal_trace_operator_square_on
    {N D : ℕ} (eig v : Fin N → ℝ) (active : Fin N → Prop)
    (hD : 0 < D) (hpos : ∀ i, 0 ≤ eig i)
    (hmult : ∀ i, active i → 0 < eig i →
      D ≤ (Finset.univ.filter (fun j => eig j = eig i)).card)
    (hv : ∀ i, ¬ active i → v i = 0) :
    ∑ i : Fin N, eig i * v i ^ 2 ≤
      ((∑ j : Fin N, eig j) / (D : ℝ)) *
        ∑ i : Fin N, v i ^ 2 := by
  have hDreal : (0 : ℝ) < D := by exact_mod_cast hD
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  by_cases hai : active i
  · have heig := unitary_positive_eigen_le_trace eig hpos i (hmult i hai)
    have hdiv : eig i ≤ (∑ j : Fin N, eig j) / (D : ℝ) :=
      (le_div_iff₀ hDreal).mpr (by nlinarith [heig])
    exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
  · simp [hv i hai]

/-- For the actual finite-group convolution operator, a chosen real
orthonormal eigenbasis of `L_f*L_f` and its Parseval/quadratic identities
turn positive Gram-eigenvalue multiplicity into the squared L² bound.
The basis identities and multiplicity are the remaining external spectral
and representation inputs; no operator estimate is assumed. -/
theorem unitary_left_convolution_square_of_gram_eigenbasis
    {N D : ℕ} (H : Subgroup G) (f : G → ℝ)
    (b : Basis (Fin N) ℝ (G → ℝ))
    (eig : Fin N → ℝ) (hD : 0 < D)
    (heig : ∀ i, unitaryGramLinear f (b i) = eig i • b i)
    (hpos : ∀ i, 0 ≤ eig i)
    (active : Fin N → Prop)
    (hmult : ∀ i, active i → 0 < eig i →
      D ≤ (Finset.univ.filter (fun j => eig j = eig i)).card)
    (hcoeffOutside : ∀ ψ : G → ℝ,
      (∀ x, unitaryContactProjection H ψ x = 0) →
      ∀ i, ¬ active i → b.repr ψ i = 0)
    (hparseval : ∀ ψ : G → ℝ,
      (∑ i : Fin N, (b.repr ψ i) ^ 2) = ∑ x : G, ψ x ^ 2)
    (hquad : ∀ ψ : G → ℝ,
      (∑ x : G, unitaryFiniteConvolution f ψ x ^ 2) =
        ∑ i : Fin N, eig i * (b.repr ψ i) ^ 2)
    (ψ : G → ℝ)
    (hker : ∀ x, unitaryContactProjection H ψ x = 0) :
    (∑ x : G, unitaryFiniteConvolution f ψ x ^ 2) ≤
      (((Fintype.card G : ℝ) * ∑ z : G, f z ^ 2) / (D : ℝ)) *
        ∑ x : G, ψ x ^ 2 := by
  have htrace := unitary_gram_eigenbasis_trace f b eig heig
  calc
    (∑ x : G, unitaryFiniteConvolution f ψ x ^ 2) =
        ∑ i : Fin N, eig i * (b.repr ψ i) ^ 2 := hquad ψ
    _ ≤ ((∑ j : Fin N, eig j) / (D : ℝ)) *
          ∑ i : Fin N, (b.repr ψ i) ^ 2 :=
      unitary_positive_diagonal_trace_operator_square_on eig (b.repr ψ)
        active hD hpos hmult (hcoeffOutside ψ hker)
    _ = (((Fintype.card G : ℝ) * ∑ z : G, f z ^ 2) / (D : ℝ)) *
          ∑ x : G, ψ x ^ 2 := by rw [htrace, hparseval]

omit [Group G] in
/-- Parseval in the genuine finite Euclidean counting space, derived from
Mathlib's orthonormal-basis theorem. -/
theorem unitary_euclidean_orthonormal_parseval
    {I : Type} [Fintype I] (b : OrthonormalBasis I ℝ (EuclideanSpace ℝ G))
    (v : EuclideanSpace ℝ G) :
    (∑ i : I, (b.repr v i) ^ 2) = ∑ x : G, (v x) ^ 2 := by
  have h := b.sum_sq_norm_inner v
  simp_rw [← b.repr_apply_apply, Real.norm_eq_abs, sq_abs] at h
  rw [EuclideanSpace.norm_eq] at h
  simp_rw [Real.norm_eq_abs, sq_abs] at h
  rw [Real.sq_sqrt (sum_nonneg fun x _ => sq_nonneg _)] at h
  exact h

omit [Group G] in
/-- Quadratic form of a real self-adjoint operator in an orthonormal
eigenbasis. This is the spectral equality used for the Gram operator. -/
theorem unitary_euclidean_orthonormal_eigen_quadratic
    {I : Type} [Fintype I]
    (b : OrthonormalBasis I ℝ (EuclideanSpace ℝ G))
    (T : Module.End ℝ (EuclideanSpace ℝ G)) (eig : I → ℝ)
    (heig : ∀ i, T (b i) = eig i • b i)
    (v : EuclideanSpace ℝ G) :
    ⟪T v, v⟫_ℝ = ∑ i : I, eig i * (b.repr v i) ^ 2 := by
  have hsum : T v = ∑ i : I, (b.repr v i) • T (b i) := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul]
  rw [hsum, sum_inner]
  apply sum_congr rfl
  intro i hi
  rw [heig, inner_smul_left, inner_smul_left]
  rw [← b.repr_apply_apply v i]
  simp [pow_two, mul_assoc, mul_left_comm, mul_comm]

omit [Group G] in
/-- The Gram-style quadratic bound on a kernel-supported vector follows
from a genuine orthonormal eigenbasis. Parseval and the quadratic spectral
identity are theorems above, rather than external assumptions. -/
theorem unitary_euclidean_orthonormal_eigen_bound_on
    {I : Type} [Fintype I] [DecidableEq I]
    {D : ℕ} (hD : 0 < D)
    (b : OrthonormalBasis I ℝ (EuclideanSpace ℝ G))
    (T : Module.End ℝ (EuclideanSpace ℝ G)) (eig : I → ℝ)
    (heig : ∀ i, T (b i) = eig i • b i)
    (hpos : ∀ i, 0 ≤ eig i)
    (active : I → Prop)
    (hmult : ∀ i, active i → 0 < eig i →
      D ≤ (Finset.univ.filter (fun j => eig j = eig i)).card)
    (v : EuclideanSpace ℝ G)
    (hv : ∀ i, ¬ active i → b.repr v i = 0) :
    ⟪T v, v⟫_ℝ ≤ ((∑ i : I, eig i) / (D : ℝ)) *
      ∑ x : G, (v x) ^ 2 := by
  have hDreal : (0 : ℝ) < D := by exact_mod_cast hD
  have hpoint (i : I) : eig i * (b.repr v i) ^ 2 ≤
      ((∑ j : I, eig j) / (D : ℝ)) * (b.repr v i) ^ 2 := by
    by_cases hai : active i
    · by_cases hei : eig i = 0
      · simpa [hei] using
          (mul_nonneg
            (div_nonneg (sum_nonneg fun j _ => hpos j) hDreal.le)
            (sq_nonneg (b.repr v i)))
      · have hipos : 0 < eig i := lt_of_le_of_ne (hpos i) (Ne.symm hei)
        let s : Finset I := Finset.univ.filter (fun j => eig j = eig i)
        have hs : (∑ j ∈ s, eig j) = (s.card : ℝ) * eig i := by
          calc
            _ = ∑ _j ∈ s, eig i := by
              apply sum_congr rfl
              intro j hj
              rw [(Finset.mem_filter.mp hj).2]
            _ = _ := by simp
        have hc : (D : ℝ) ≤ s.card := by exact_mod_cast hmult i hai hipos
        have hle : (D : ℝ) * eig i ≤ ∑ j : I, eig j := by
          calc
            _ ≤ (s.card : ℝ) * eig i :=
              mul_le_mul_of_nonneg_right hc (hpos i)
            _ = ∑ j ∈ s, eig j := hs.symm
            _ ≤ ∑ j : I, eig j := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro j hj; exact Finset.mem_univ j
              · intro j hj hnot; exact hpos j
        exact mul_le_mul_of_nonneg_right
          ((le_div_iff₀ hDreal).mpr (by nlinarith [hle])) (sq_nonneg _)
    · simp [hv i hai]
  calc
    ⟪T v, v⟫_ℝ = ∑ i : I, eig i * (b.repr v i) ^ 2 :=
      unitary_euclidean_orthonormal_eigen_quadratic b T eig heig v
    _ ≤ ((∑ j : I, eig j) / (D : ℝ)) *
          ∑ i : I, (b.repr v i) ^ 2 := by
            rw [mul_sum]
            exact sum_le_sum (fun i _ => hpoint i)
    _ = ((∑ j : I, eig j) / (D : ℝ)) *
          ∑ x : G, (v x) ^ 2 := by
            rw [unitary_euclidean_orthonormal_parseval b v]

/-- Transport the concrete Gram endomorphism to the Euclidean counting
space where Mathlib's orthonormal-basis API applies. -/
noncomputable def unitaryGramEuclidean (f : G → ℝ) :
    Module.End ℝ (EuclideanSpace ℝ G) :=
  ((EuclideanSpace.equiv G ℝ).symm.toLinearEquiv.toLinearMap).comp
    ((unitaryGramLinear f).comp
      (EuclideanSpace.equiv G ℝ).toLinearEquiv.toLinearMap)

/-- The Euclidean Gram quadratic form is the squared counting norm of
left convolution. -/
theorem unitary_gram_euclidean_quadratic (f : G → ℝ)
    (v : EuclideanSpace ℝ G) :
    ⟪unitaryGramEuclidean f v, v⟫_ℝ =
      ∑ x : G, unitaryFiniteConvolution f (fun y => v y) x ^ 2 := by
  have h := unitary_left_convolution_adjoint_sum
    (fun z => f z⁻¹)
    (unitaryFiniteConvolution f (fun y => v y))
    (fun y => v y)
  simp only [inv_inv] at h
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial]
  change (∑ x : G,
    v x * unitaryGramLinear f (fun y => v y) x) = _
  simpa [unitaryGramLinear, LinearMap.comp_apply,
    unitaryLeftConvolutionLinear, pow_two, mul_comm] using h

/-- Transport preserves the checked Gram trace when moving from functions
to the Euclidean counting space. -/
theorem unitary_gram_euclidean_trace (f : G → ℝ) :
    LinearMap.trace ℝ (EuclideanSpace ℝ G) (unitaryGramEuclidean f) =
      (Fintype.card G : ℝ) * ∑ z : G, f z ^ 2 := by
  have h := LinearMap.trace_conj' (unitaryGramLinear f)
    (EuclideanSpace.equiv G ℝ).symm.toLinearEquiv
  rw [unitary_gram_linear_trace] at h
  simpa [unitaryGramEuclidean, LinearEquiv.conj] using h

/-- Every real eigenvalue of the positive Gram operator is nonnegative. -/
theorem unitary_gram_euclidean_eigen_nonneg
    {I : Type} [Fintype I]
    (f : G → ℝ) (b : OrthonormalBasis I ℝ (EuclideanSpace ℝ G))
    (eig : I → ℝ)
    (heig : ∀ i, unitaryGramEuclidean f (b i) = eig i • b i)
    (i : I) : 0 ≤ eig i := by
  have h := unitary_gram_euclidean_quadratic f (b i)
  rw [heig i, real_inner_smul_left, real_inner_self_eq_norm_sq,
    b.norm_eq_one] at h
  norm_num at h
  rw [h]
  exact sum_nonneg (fun x _ => sq_nonneg _)

/-- The actual real convolution estimate from a genuine orthonormal
eigenbasis of its Gram operator. Parseval, the Gram quadratic identity,
and basis-independent trace are all discharged above. Multiplicity and
identification of the kernel-supported indices remain separate inputs. -/
theorem unitary_left_convolution_square_of_orthonormal_gram
    {N D : ℕ} (H : Subgroup G) (f : G → ℝ) (hD : 0 < D)
    (b : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ G))
    (eig : Fin N → ℝ)
    (heig : ∀ i, unitaryGramEuclidean f (b i) = eig i • b i)
    (active : Fin N → Prop)
    (hmult : ∀ i, active i → 0 < eig i →
      D ≤ (Finset.univ.filter (fun j => eig j = eig i)).card)
    (houtside : ∀ v : EuclideanSpace ℝ G,
      (∀ x, unitaryContactProjection H (fun y => v y) x = 0) →
      ∀ i, ¬ active i → b.repr v i = 0)
    (v : EuclideanSpace ℝ G)
    (hker : ∀ x, unitaryContactProjection H (fun y => v y) x = 0) :
    (∑ x : G, unitaryFiniteConvolution f (fun y => v y) x ^ 2) ≤
      (((Fintype.card G : ℝ) * ∑ z : G, f z ^ 2) / (D : ℝ)) *
        ∑ x : G, (v x) ^ 2 := by
  have htrace : (∑ i : Fin N, eig i) =
      (Fintype.card G : ℝ) * ∑ z : G, f z ^ 2 := by
    rw [← unitary_trace_eq_eigenvalue_sum b.toBasis
      (unitaryGramEuclidean f) eig heig]
    exact unitary_gram_euclidean_trace f
  have hbound := unitary_euclidean_orthonormal_eigen_bound_on
    hD b (unitaryGramEuclidean f) eig heig
      (unitary_gram_euclidean_eigen_nonneg f b eig heig)
      active hmult v
      (houtside v hker)
  rw [unitary_gram_euclidean_quadratic, htrace] at hbound
  exact hbound

end Manin
