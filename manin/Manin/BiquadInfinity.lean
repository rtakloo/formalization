import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Commute.Units

/-! Example 9.3. The projective chart at infinity in dimension four.
The transition matrix has the new differentials as its columns.
Its determinant has pole order five at a local equation of infinity. -/
namespace Manin

variable {K : Type*} [Field K]

noncomputable def biquadInfinity (x : Fin 4 → K) (j : Fin 4) : K :=
  if j = 0 then (x 0)⁻¹ else x j / x 0

noncomputable def biquadInfinityMatrix (x : Fin 4 → K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j =>
    if j = 0 then (if i = 0 then -((x 0)⁻¹ ^ 2) else 0)
    else (if i = 0 then x j * (-((x 0)⁻¹ ^ 2)) else 0) +
      (if i = j then (x 0)⁻¹ else 0)

theorem biquad_infinity_differential {R M : Type*} [CommRing R] [Algebra R K]
    [AddCommGroup M] [Module R M] [Module K M] (D : Derivation R K M)
    (x : Fin 4 → K) (j : Fin 4) :
    D (biquadInfinity x j) = ∑ i, biquadInfinityMatrix x i j • D (x i) := by
  by_cases hj : j = 0
  · simp only [biquadInfinity,biquadInfinityMatrix,Matrix.of_apply,if_pos hj,
      D.leibniz_inv,ite_smul,zero_smul,Fintype.sum_ite_eq']
  · simp only [biquadInfinity,biquadInfinityMatrix,Matrix.of_apply,if_neg hj,div_eq_mul_inv,
      D.leibniz,D.leibniz_inv,add_smul,ite_smul,zero_smul,Finset.sum_add_distrib,
      Fintype.sum_ite_eq',smul_smul]

theorem biquad_infinity_kaehler (R : Type*) [CommRing R] [Algebra R K]
    (x : Fin 4 → K) (j : Fin 4) :
    KaehlerDifferential.D R K (biquadInfinity x j) =
      ∑ i, biquadInfinityMatrix x i j • KaehlerDifferential.D R K (x i) :=
  biquad_infinity_differential (KaehlerDifferential.D R K) x j

theorem biquad_infinity_det (x : Fin 4 → K) :
    (biquadInfinityMatrix x).det = -((x 0)⁻¹ ^ 5) := by
  have h : (biquadInfinityMatrix x).BlockTriangular id := by
    intro i j hij
    change j < i at hij
    have hi : i ≠ 0 := (lt_of_le_of_lt (Fin.zero_le j) hij).ne'
    simp [biquadInfinityMatrix,hi,hij.ne']
  rw [Matrix.det_of_upperTriangular h,Fin.prod_univ_succ]
  simp only [biquadInfinityMatrix,Matrix.of_apply,Fin.succ_ne_zero,ite_false,eq_self_iff_true,ite_true,
    zero_add,Finset.prod_const,Finset.card_univ,Fintype.card_fin,neg_mul,← pow_add]

theorem biquad_infinity_jacobian {R : Type*} [CommRing R] [Algebra R K]
    (x : Fin 4 → K) (D : Fin 4 → Derivation R K K)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) :
    (Matrix.of fun i j => D i (biquadInfinity x j)).det = -((x 0)⁻¹ ^ 5) := by
  have he : (Matrix.of fun i j => D i (biquadInfinity x j)) = biquadInfinityMatrix x := by
    ext i j
    rw [Matrix.of_apply,biquad_infinity_differential,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [hD,if_pos rfl,smul_eq_mul,mul_one]
    · intro k _ hk
      rw [hD,if_neg (Ne.symm hk),smul_zero]
  rw [he,biquad_infinity_det]

theorem biquad_infinity_pole {A : Type*} [CommRing A] (e : A →+* K)
    (he : Function.Injective e) (x : Fin 4 → K) {w : A} (hw : e w = x 0)
    (hne : x 0 ≠ 0) (hnu : ¬ IsUnit w) :
    (biquadInfinityMatrix x).det * x 0 ^ 5 = -1 ∧
      ∀ m : ℕ, m < 5 → (biquadInfinityMatrix x).det * x 0 ^ m ∉ Set.range e := by
  have hd : (biquadInfinityMatrix x).det * x 0 ^ 5 = -1 := by
    rw [biquad_infinity_det,neg_mul,← mul_pow,inv_mul_cancel₀ hne,one_pow]
  refine ⟨hd,fun m hm => ?_⟩
  rintro ⟨a,ha⟩
  have ha' : a * w ^ (5-m) = -1 := by
    apply he
    rw [map_mul,map_pow,hw,ha,mul_assoc,← pow_add,Nat.add_sub_of_le hm.le,
      hd,map_neg,map_one]
  have hu : IsUnit (a * w ^ (5-m)) := by rw [ha']; exact isUnit_neg_one
  exact hnu ((isUnit_pow_iff (Nat.sub_pos_of_lt hm).ne').mp
    (isUnit_of_mul_isUnit_right hu))

open Multiplicative

theorem biquad_infinity_valuation (v : Valuation K ℤₘ₀) (x : Fin 4 → K)
    (h : v (x 0) = ofAdd (-1 : ℤ)) :
    v (biquadInfinityMatrix x).det = ofAdd (5 : ℤ) := by
  rw [biquad_infinity_det,v.map_neg,map_pow,v.map_inv,h,ofAdd_neg,WithZero.coe_inv,
    inv_inv,← WithZero.coe_pow,← ofAdd_nsmul]
  norm_num

end Manin
