import QuadraticTwists.FirstLocal

/-! # Product first-moment model for sets of primes that may grow with weight -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Sieve Transfer MeasureTheory Finset Real
open scoped Classical

variable (D : Twist) (S : Finset ℕ)

def baseLaw := Measure.pi fun _ : ↥S => satoTate
def tiltLaw (x : Cube S) := ∏ p : ↥S, localWeight p.val (alpha D p.val) (x p)
def short (x : Cube S) := ∑ p : ↥S, alpha D p.val * (x p).val

theorem finite_base : IsProbabilityMeasure (baseLaw S) := by
  letI := satoTate_probability
  unfold baseLaw
  infer_instance

theorem short_cont : Continuous (short D S) := by
  unfold short
  fun_prop

variable (hp : ∀ p ∈ S, Nat.Prime p)
    (ha : ∀ p ∈ S, alpha D p ^ 2 = 1/(p:ℝ))

include hp

theorem tilt_cont : Continuous (tiltLaw D S) :=
  continuous_finset_prod _ fun p _ => (local_continuous (hp _ p.property) _).comp (continuous_apply _)

theorem tilt_pos (x : Cube S) : 0 ≤ tiltLaw D S x :=
  prod_nonneg fun p _ => local_nonneg (hp _ p.property) _ _

include ha

theorem tilt_basis {n : ℕ} (hn : LocalIndex S n) :
    (∫ x, basis n x * tiltLaw D S x ∂baseLaw S) = alpha D n := by
  letI := satoTate_probability
  simp_rw [basis_product hn,tiltLaw,← prod_mul_distrib]
  unfold baseLaw
  rw [cube_integral_prod satoTate S (fun p x =>
    Typical.U (n.factorization p.val) x.val * localWeight p.val (alpha D p.val) x)]
  let f : ℕ →* ℝ := ⟨⟨alpha D,alpha_one D⟩,SecondStart.alpha_mul D⟩
  have he := congrArg f (local_pow_product hn)
  rw [map_prod] at he
  refine Eq.trans ?_ he
  exact prod_congr rfl fun p _ => by
    rw [map_pow]
    exact local_average (hp _ p.property) (ha _ p.property) _

def errorConst := (remainder+1) * Cost.zetaBound (1/2)

theorem tilt_exp {h : ℝ} (hh : |h| = 1) :
    (∫ x, exp (h * short D S x) * tiltLaw D S x ∂baseLaw S) ≤
      exp ((h+1/2)*(∑ p ∈ S, 1/(p:ℝ)) + errorConst) := by
  letI := satoTate_probability
  let f := fun (p : ↥S) (x : Axis) =>
    exp (h * alpha D p.val * x.val) * localWeight p.val (alpha D p.val) x
  have e (x : Cube S) : exp (h * short D S x) * tiltLaw D S x = ∏ p : ↥S, f p (x p) := by
    simp only [short,tiltLaw,f,prod_mul_distrib,← Real.exp_sum,Finset.mul_sum,mul_assoc]
  simp_rw [e]
  unfold baseLaw
  rw [cube_integral_prod satoTate S f]
  have ho (p : ↥S) (_ : p ∈ univ) : 0 ≤ ∫ x, f p x ∂satoTate :=
    integral_nonneg fun x => mul_nonneg (exp_pos _).le (local_nonneg (hp _ p.property) _ _)
  apply (prod_le_prod ho (fun p _ => local_exp (hp _ p.property) (ha _ p.property) hh)).trans
  rw [← Real.exp_sum,Real.exp_le_exp,sum_add_distrib,← mul_sum,← mul_sum,
    sum_coe_sort S (fun p => 1/(p:ℝ)),sum_coe_sort S (fun p => 1/(p:ℝ)^(3/2:ℝ))]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by unfold remainder; positivity : 0 ≤ remainder+1)
  unfold Cost.zetaBound
  rw [show (1:ℝ)+1/2 = 3/2 by norm_num]
  exact (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2)).sum_le_tsum _
    (fun _ _ => by positivity)

theorem tilt_polynomial (j : ℕ) (hj : 0 < j) :
    (∫ x, Gaussian.F j (-short D S x) * tiltLaw D S x ∂baseLaw S) ≤
      exp ((-1+1/2)*(∑ p ∈ S, 1/(p:ℝ)) + errorConst) +
      exp (-(2:ℝ)*j) * exp ((1+1/2)*(∑ p ∈ S, 1/(p:ℝ)) + errorConst) := by
  letI := finite_base S
  let f := fun (h : ℝ) x => exp (h * short D S x) * tiltLaw D S x
  have hi (h : ℝ) : Integrable (f h) (baseLaw S) :=
    (((continuous_const.mul (short_cont D S)).rexp).mul (tilt_cont D S hp)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hf : Continuous (fun x => Gaussian.F j (-short D S x) * tiltLaw D S x) :=
    ((continuous_const.add ((short_cont D S).neg.div_const _)).pow _).mul (tilt_cont D S hp)
  have he : Integrable (fun x => f (-1) x + exp (-(2:ℝ)*j)*f 1 x) (baseLaw S) :=
    (hi _).add ((hi _).const_mul _)
  refine (integral_mono (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) he ?_).trans ?_
  · intro x
    refine (mul_le_mul_of_nonneg_right (Gaussian.F_upper hj (-short D S x)).1 (tilt_pos D S hp x)).trans_eq ?_
    simp only [f,sub_neg_eq_add,Real.exp_add,neg_one_mul,one_mul,add_mul,mul_assoc]
  rw [integral_add (hi _) ((hi _).const_mul _),integral_const_mul]
  exact add_le_add (tilt_exp D S hp ha (by norm_num : |(-1:ℝ)| = 1))
    (mul_le_mul_of_nonneg_left (tilt_exp D S hp ha (by norm_num : |(1:ℝ)| = 1)) (exp_pos _).le)

end QuadraticTwists.Arithmetic.Joint.LogTilt
