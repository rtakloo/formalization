import QuadraticTwists.SimpleZeroTensor

/-! §21.1. Exact generating functions of the signed coefficient tests.
All derivatives are of finite sums. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve TraceError Filter Topology Finset Real Squarefree Typical HarmonicBox SharpDiagonal
open scoped Classical

variable (B : Box) (w v : ℝ → ℝ)

def singleGenerating (B : Box) (w : ℝ → ℝ) (s : ℝ) :=
  ∑ m, firstWeight B w m * z B.J s (ix B m)

theorem single_product (s : ℝ) (m : Divisor B.Place) (S : Finset B.Place) :
    alpha B.J.D (partialNum B m S)^2 * z B.J s (partialNum B m S) =
      ∏ j ∈ S, if m j then z B.J s j.val / B.p j else 1 := by
  induction S using Finset.induction_on with
  | empty => simp [partialNum,alpha_one,z_one]
  | @insert j S hj ih =>
    rw [prod_insert hj,show partialNum B m (insert j S) =
      (if m j then j.val else 1) * partialNum B m S from prod_insert hj]
    cases h : m j
    · simpa using ih
    simp only [if_true]
    rw [z_mul _ _ (in_support B _ j.property).pos (partial_pos B m S),SecondStart.alpha_mul,
      mul_pow,alpha_support,← ih,Box.p]
    ring

theorem single_tensor (s : ℝ) :
    singleGenerating B w s =
      (∑ d, profileOf B w d * ∏ j : B.Place, if d j then
        (2-z B.J s j.val)/(B.p j-1) else 1) / (factor B.J B.P*T B.J) := by
  unfold singleGenerating firstWeight
  simp only [div_mul_eq_mul_div,← sum_div]
  apply congrArg (· / (factor B.J B.P*T B.J))
  let u := fun j : B.Place => z B.J s j.val / B.p j
  have h (m : Divisor B.Place) :
      alpha B.J.D (ix B m)^2 * z B.J s (ix B m) =
        ∏ j, if m j then u j else 1 := by rw [← num_univ]; exact single_product B s m _
  simp_rw [mul_assoc (Squarefree.coeff _ _ _),h]
  rw [Squarefree.polynomial]
  refine sum_congr rfl fun d _ => congrArg (profileOf B w d * ·) ?_
  refine prod_congr rfl fun j _ => ?_
  unfold u
  rw [mul_div_cancel₀ _ (zero_lt_one.trans (B.prime_gt j)).ne']

theorem exp_step (x s : ℝ) : HasDerivAt (fun s => exp (-s*x)) (-x * exp (-s*x)) s := by
  convert (((hasDerivAt_id' s).neg.mul_const x).exp) using 1
  ring

theorem single_jet (n : ℕ) (s : ℝ) :
    iteratedDeriv n (singleGenerating B w) s =
      ∑ m, firstWeight B w m * ((-coordLog B.J (ix B m))^n * z B.J s (ix B m)) := by
  induction n generalizing s with
  | zero => simp [singleGenerating]
  | succ n ih =>
    rw [iteratedDeriv_succ,funext ih]
    apply HasDerivAt.deriv
    apply HasDerivAt.sum
    intro m _
    let x := coordLog B.J (ix B m)
    convert (((exp_step x s).const_mul ((-x)^n)).const_mul (firstWeight B w m)) using 1
    unfold x z
    ring

theorem single_coeff (n : ℕ) :
    iteratedDeriv n (singleGenerating B w) 0 = (-1:ℝ)^n * singleMoment B w n := by
  rw [single_jet,singleMoment,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  simp only [z,neg_zero,zero_mul,exp_zero,neg_pow (coordLog B.J (ix B m))]
  ring

theorem pair_deriv (f : ℝ → Kernel) (g : Kernel) (s : ℝ)
    (h : ∀ x y, HasDerivAt (fun t => f t x y) (g x y) s) :
    HasDerivAt (fun t => pairFunctional B w v (f t)) (pairFunctional B w v g) s := by
  simp only [pairFunctional,LinearMap.coe_mk,AddHom.coe_mk,pairTerm,actAt]
  apply HasDerivAt.div_const
  apply HasDerivAt.sum
  intro m _
  apply HasDerivAt.sum
  intro n _
  apply HasDerivAt.const_mul
  apply HasDerivAt.const_mul
  apply HasDerivAt.sum
  intro b _
  apply HasDerivAt.const_mul
  apply HasDerivAt.sum
  intro d _
  exact h _ _

def mixedGenerating (B : Box) (w v : ℝ → ℝ) (s t : ℝ) :=
  pairFunctional B w v (zetaTest s t)

theorem mixed_right_jet (n : ℕ) (s t : ℝ) :
    iteratedDeriv n (mixedGenerating B w v s) t =
      pairFunctional B w v (fun x y => exp (-s*x) * ((-y)^n * exp (-t*y))) := by
  induction n generalizing t with
  | zero => simp only [iteratedDeriv_zero,pow_zero,one_mul]; rfl
  | succ n ih =>
    rw [iteratedDeriv_succ,funext ih]
    apply HasDerivAt.deriv
    apply pair_deriv
    intro x y
    convert (((exp_step y t).const_mul ((-y)^n)).const_mul (exp (-s*x))) using 1
    ring

theorem mixed_jet (m n : ℕ) (s t : ℝ) :
    iteratedDeriv m (fun u => iteratedDeriv n (mixedGenerating B w v u) t) s =
      pairFunctional B w v (fun x y => ((-x)^m * exp (-s*x)) * ((-y)^n * exp (-t*y))) := by
  induction m generalizing s with
  | zero => simp [mixed_right_jet]
  | succ m ih =>
    rw [iteratedDeriv_succ,funext ih]
    apply HasDerivAt.deriv
    apply pair_deriv
    intro x y
    convert (((exp_step x s).const_mul ((-x)^m)).mul_const ((-y)^n * exp (-t*y))) using 1
    ring

theorem mixed_coeff (m n : ℕ) :
    iteratedDeriv m (fun u => iteratedDeriv n (mixedGenerating B w v u) 0) 0 =
      (-1:ℝ)^(m+n) * pairFunctional B w v (DiffTrace.power m n) := by
  rw [mixed_jet]
  have he : (fun x y : ℝ => ((-x)^m * exp (-0*x)) * ((-y)^n * exp (-0*y))) =
      (-1:ℝ)^(m+n) • DiffTrace.power m n := by
    funext x y
    simp only [DiffTrace.power,Pi.smul_apply,smul_eq_mul,neg_zero,zero_mul,exp_zero,neg_pow x,neg_pow y,pow_add]
    ring
  rw [he,map_smul,smul_eq_mul]

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
