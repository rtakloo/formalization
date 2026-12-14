import QuadraticTwists.FirstLaw

/-! # Both signs of the exponential moment under the local first-moment law -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Sieve Transfer MeasureTheory Finset Real
open Typical.Tilt

def remainder := (exp 4 + 13)*8

theorem local_exp {p : ℕ} (hp : p.Prime) {a h : ℝ} (ha : a^2 = 1/(p:ℝ)) (hh : |h| = 1) :
    (∫ x : Axis, exp (h*a*x.val) * localWeight p a x ∂satoTate) ≤
      exp ((h+1/2)*(1/(p:ℝ)) + (remainder+1)*(1/(p:ℝ)^(3/2:ℝ))) := by
  letI := satoTate_probability
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hs := size hp' ha
  let f := fun (j : ℕ) (x : Axis) => Typical.U j x.val * localWeight p a x
  have hi (j : ℕ) : Integrable (f j) satoTate :=
    ((U_continuous j).mul (local_continuous hp a)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hv (j : ℕ) : (∫ x, f j x ∂satoTate) = a^j := local_average hp ha j
  let c := 1 + a^2/2 + remainder * |a|^3
  let g := fun x => c*f 0 x + h*a*f 1 x + (a^2/2)*f 2 x
  have hg : Integrable g satoTate :=
    (((hi 0).const_mul c).add ((hi 1).const_mul (h*a))).add ((hi 2).const_mul _)
  have hi' : Integrable (fun x : Axis => exp (h*a*x.val) * localWeight p a x) satoTate :=
    (((continuous_const.mul continuous_subtype_val).rexp).mul (local_continuous hp a)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine (integral_mono hi' hg ?_).trans ?_
  · intro x
    have hx : |h*a*x.val| ≤ 2*|a| := by
      rw [abs_mul,abs_mul,hh,one_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr x.property) (abs_nonneg _)
    have ht := (abs_le.mp (exp_cubic (hx.trans (by linarith)))).2
    have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx 3)
      (by positivity : 0 ≤ exp 4 + 13)
    have hs' : h^2 = 1 := by rw [← sq_abs,hh,one_pow]
    rw [mul_pow,mul_pow,hs'] at ht
    have hpt : exp (h*a*x.val) ≤ c + h*a*x.val + a^2/2*(x.val^2-1) := by
      unfold c remainder
      linarith only [ht,hb]
    exact (mul_le_mul_of_nonneg_right hpt (local_nonneg hp a x)).trans_eq (by
      simp only [g,f,Typical.U]; ring)
  · have hi₂ : Integrable (fun x => c*f 0 x + h*a*f 1 x) satoTate :=
      ((hi 0).const_mul c).add ((hi 1).const_mul _)
    unfold g
    rw [integral_add hi₂ ((hi 2).const_mul _),integral_add ((hi 0).const_mul _) ((hi 1).const_mul _),
      integral_const_mul,integral_const_mul,integral_const_mul,hv,hv,hv,← cubic_scale hp' ha,← ha]
    refine le_trans ?_ (add_one_le_exp _)
    have he := pow_le_pow_of_le_one (abs_nonneg a) hs (by decide : 3 ≤ 4)
    rw [Even.pow_abs (by decide : Even 4)] at he
    unfold c
    linarith only [he,show 0 ≤ |a|^3 by positivity]

end QuadraticTwists.Arithmetic.Joint.LogTilt
