import Mathlib.RingTheory.Derivation.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Example 9.3. Evaluate the wedge of the logarithmic differentials
on chart derivations. An integral monomial change multiplies this
coefficient by its determinant. At a boundary divisor in a smooth
chart, one coordinate is a parameter and the other coordinates are
units. The calculation works for any finite number of coordinates,
in particular for the three coordinates of the norm torus. -/
namespace Manin
open Multiplicative IsDedekindDomain

variable {F K I : Type*} [Field F] [Field K] [Algebra F K]

theorem biquad_toric_log_product (D : Derivation F K K) (x : I → K)
    (hx : ∀ i, x i ≠ 0) (s : Finset I) :
    D (∏ i ∈ s, x i) / (∏ i ∈ s, x i) = ∑ i ∈ s, D (x i) / x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [D.map_one_eq_zero]
  | @insert i s hi ih =>
    have hs : (∏ j ∈ s, x j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hx j
    rw [Finset.prod_insert hi,Finset.sum_insert hi,← ih,D.leibniz,smul_eq_mul,smul_eq_mul]
    field_simp [hx i,hs]
    ring

theorem biquad_toric_log_power (D : Derivation F K K) {x : K} (hx : x ≠ 0) (a : ℤ) :
    D (x ^ a) / (x ^ a) = (a : K) * (D x / x) := by
  rw [D.leibniz_zpow,smul_eq_mul,zsmul_eq_mul,zpow_sub₀ hx,zpow_one]
  field_simp [hx,zpow_ne_zero a hx]
  ring

variable [Fintype I] [DecidableEq I]

noncomputable def biquadToricMonomial (A : Matrix I I ℤ) (x : I → K) (i : I) : K :=
  ∏ j, x j ^ A i j

noncomputable def biquadLogJacobian (D : I → Derivation F K K) (x : I → K) :
    Matrix I I K :=
  Matrix.of fun i j => D j (x i) / x i

theorem biquad_toric_change (D : I → Derivation F K K) (A : Matrix I I ℤ)
    (x : I → K) (hx : ∀ i, x i ≠ 0) :
    (biquadLogJacobian D (biquadToricMonomial A x)).det =
      (A.det : K) * (biquadLogJacobian D x).det := by
  have he : biquadLogJacobian D (biquadToricMonomial A x) =
      (A.map (fun a => (a : K))) * biquadLogJacobian D x := by
    ext i j
    change D j (∏ k, x k ^ A i k) / (∏ k, x k ^ A i k) = _
    rw [biquad_toric_log_product (D j) (fun k => x k ^ A i k)
      (fun k => zpow_ne_zero _ (hx k)),Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => biquad_toric_log_power (D j) (hx k) (A i k)
  rw [he,Matrix.det_mul,Int.cast_det]

theorem biquad_toric_chart (D : I → Derivation F K K) (A : Matrix I I ℤ)
    (x : I → K) (hD : ∀ i j, D j (x i) = if i = j then 1 else 0) :
    (biquadLogJacobian D (biquadToricMonomial A x)).det =
      (A.det : K) * ∏ i, (x i)⁻¹ := by
  have hx (i : I) : x i ≠ 0 := by
    intro h
    have hi := hD i i
    rw [h,map_zero,if_pos rfl] at hi
    exact zero_ne_one hi
  have he : biquadLogJacobian D x = Matrix.diagonal (fun i => (x i)⁻¹) := by
    ext i j
    change D j (x i) / x i = _
    rw [hD,Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij,one_div]
  rw [biquad_toric_change D A x hx,he,Matrix.det_diagonal]

theorem biquad_toric_pole (D : I → Derivation F K K) (A : Matrix I I ℤ)
    (hA : IsUnit A.det) (x : I → K) (hD : ∀ i j, D j (x i) = if i = j then 1 else 0)
    (v : Valuation K ℤₘ₀) (j : I) (hj : v (x j) = ofAdd (-1 : ℤ))
    (hu : ∀ i, i ≠ j → v (x i) = 1) :
    v (biquadLogJacobian D (biquadToricMonomial A x)).det = ofAdd (1 : ℤ) := by
  have hdet : v (A.det : K) = 1 := by
    rcases Int.isUnit_iff.mp hA with h|h
    · rw [h,Int.cast_one,v.map_one]
    · rw [h,Int.cast_neg,Int.cast_one,v.map_neg,v.map_one]
  rw [biquad_toric_chart D A x hD,v.map_mul,hdet,one_mul,map_prod,
    Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [v.map_inv,hj,ofAdd_neg,WithZero.coe_inv,inv_inv]
  · intro i _ hij
    rw [v.map_inv,hu i hij,inv_one]

theorem biquad_toric_parameter {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Algebra R K] [IsFractionRing R K]
    (D : I → Derivation F K K) (A : Matrix I I ℤ) (hA : IsUnit A.det)
    (x : I → R) (hD : ∀ i j, D j (algebraMap R K (x i)) = if i = j then 1 else 0)
    (v : HeightOneSpectrum R) (j : I) (hj : v.asIdeal = Ideal.span {x j})
    (hu : ∀ i, i ≠ j → IsUnit (x i)) :
    v.valuation K (biquadLogJacobian D (biquadToricMonomial A (algebraMap R K ∘ x))).det =
      ofAdd (1 : ℤ) := by
  refine biquad_toric_pole D A hA _ hD _ j ?_ ?_
  · have hne : x j ≠ 0 := fun h => v.ne_bot (hj.trans (Ideal.span_singleton_eq_bot.mpr h))
    exact (v.valuation_of_algebraMap (K := K) (x j)).trans (v.intValuation_singleton hne hj)
  intro i hij
  refine le_antisymm (v.valuation_le_one (x i)) (le_of_not_gt ?_)
  intro h
  have hm := Ideal.dvd_span_singleton.mp ((v.valuation_lt_one_iff_dvd (K := K) (x i)).mp h)
  exact v.isPrime.ne_top (v.asIdeal.eq_top_of_isUnit_mem hm (hu i hij))

end Manin
