import QuadraticTwists.DiffTraceGamma
import QuadraticTwists.DerivativeResidue

/-! The finite coefficient bridge to the product action of §21.1. -/
noncomputable section
namespace QuadraticTwists.DiffTrace
open Filter Topology Finset Residue

abbrev Basis := ℕ → ℕ → ℝ → ℝ → ℝ
abbrev Coeff := ℕ → ℕ → ℕ → ℝ

def eval (j k : ℕ) (c : Coeff) (W : Basis) (u v : ℝ) :=
  pairing j k c (fun m n => W m n u v)

theorem deriv_pairing (j k : ℕ) (c : Coeff) (W : ℕ → ℕ → ℝ → ℝ) (u : ℝ)
    (hw : ∀ m n, DifferentiableAt ℝ (W m n) u) :
    -deriv (fun t => pairing j k c (fun m n => W m n t)) u =
      pairing j k c (fun m n => -deriv (W m n) u) := by
  have h : HasDerivAt (fun t => pairing j k c (fun m n => W m n t))
      (pairing j k c (fun m n => deriv (W m n) u)) u := by
    unfold pairing
    apply HasDerivAt.sum
    intro b _
    apply HasDerivAt.sum
    intro m _
    apply HasDerivAt.sum
    exact fun n _ => (hw m n).hasDerivAt.const_mul _
  rw [h.deriv]
  simp only [pairing,mul_neg,sum_neg_distrib]

def X (W : Basis) : Basis := fun m n => dx (W m n)
def Y (W : Basis) : Basis := fun m n => dy (W m n)

theorem dx_eval (j k : ℕ) (c : Coeff) (W : Basis)
    (hw : ∀ m n u v, DifferentiableAt ℝ (fun t => W m n t v) u) :
    dx (eval j k c W) = eval j k c (X W) := by
  funext u v
  exact deriv_pairing j k c (fun m n t => W m n t v) u (fun m n => hw m n u v)

theorem dy_eval (j k : ℕ) (c : Coeff) (W : Basis)
    (hw : ∀ m n u v, DifferentiableAt ℝ (W m n u) v) :
    dy (eval j k c W) = eval j k c (Y W) := by
  funext u v
  exact deriv_pairing j k c (fun m n => W m n u) v (fun m n => hw m n u v)

def power : Basis := fun m n u v => u^m * v^n

theorem x_pow (m n : ℕ) (u v : ℝ) :
    X power m n u v = -((m:ℝ)*u^(m-1)*v^n) := by
  simp [X,power,dx,deriv_mul_const]

theorem y_pow (m n : ℕ) (u v : ℝ) :
    Y power m n u v = -(u^m*((n:ℝ)*v^(n-1))) := by
  change -deriv (fun t => u^m*t^n) v = _
  simp [deriv_const_mul]

theorem xy_pow (m n : ℕ) (u v : ℝ) :
    X (Y power) m n u v = (m:ℝ)*u^(m-1)*((n:ℝ)*v^(n-1)) := by
  change -deriv (fun t => Y power m n t v) u = _
  simp [y_pow,deriv_mul_const]

theorem yy_pow (m n : ℕ) (u v : ℝ) :
    Y (Y power) m n u v = u^m*((n:ℝ)*(((n-1:ℕ):ℝ)*v^(n-2))) := by
  change -deriv (fun t => Y power m n u t) v = _
  simp [y_pow,deriv_const_mul, Nat.sub_sub]

theorem xyy_pow (m n : ℕ) (u v : ℝ) :
    X (Y (Y power)) m n u v = -((m:ℝ)*u^(m-1)*((n:ℝ)*(((n-1:ℕ):ℝ)*v^(n-2)))) := by
  change -deriv (fun t => Y (Y power) m n t v) u = _
  simp [yy_pow,deriv_mul_const]

theorem bi_eval (j k : ℕ) (c : Coeff) (B : Bi) :
    B.pair (eval j k c power) = pairing j k c (fun m n => B.pair (power m n)) := by
  unfold Bi.pair
  have hp (m n : ℕ) (u v : ℝ) : DifferentiableAt ℝ (fun t => power m n t v) u := by
    unfold power; fun_prop
  have hp' (m n : ℕ) (u v : ℝ) : DifferentiableAt ℝ (power m n u) v := by
    unfold power; fun_prop
  have hy (m n : ℕ) (u v : ℝ) : DifferentiableAt ℝ (Y power m n u) v := by
    change DifferentiableAt ℝ (fun t => Y power m n u t) v
    simp only [y_pow]; fun_prop
  rw [dx_eval _ _ _ _ hp,dy_eval _ _ _ _ hp',
      dx_eval _ _ _ (X power) (by intros; simp only [x_pow]; fun_prop),
      dy_eval _ _ _ _ hy,
      dx_eval _ _ _ (Y power) (by intros; simp only [y_pow]; fun_prop),
      dx_eval _ _ _ (X (Y power)) (by intros; simp only [xy_pow]; fun_prop),
      dx_eval _ _ _ (Y (Y power)) (by intros; simp only [yy_pow]; fun_prop),
      dx_eval _ _ _ (X (Y (Y power))) (by intros; simp only [xyy_pow]; fun_prop)]
  simp only [eval,pairing,Finset.mul_sum,← Finset.sum_add_distrib]
  refine sum_congr rfl fun b _ => sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  unfold X Y
  ring

theorem limit_action (j k : ℕ) (B : Bi) :
    pairing j k (limitCoeff j k) (fun m n => B.pair (power m n)) =
      B.pair (D (mono j).v (mono k).v) := by
  rw [← bi_eval]
  exact congrArg B.pair (by funext u v; exact pairing_eq j k u v)

open Rank MeasureTheory
open scoped ContDiff

def rankB (a : ℝ) (g f : ℝ → ℝ) (x : ℝ) :=
  product (g x) (J a g x) (J a (J a g) x) (f x) (J a f x) (J a (J a f) x)

def coeffTest (a : ℝ) (g f : ℝ → ℝ) (m n : ℕ) :=
  ∫ x in (0:ℝ)..a, (rankB a g f x).pair (power m n)

theorem test_cont {f g : ℝ → ℝ} (a : ℝ) (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (m n : ℕ) : Continuous (fun x => (rankB a g f x).pair (power m n)) := by
  have hg0 := hg.continuous
  have hf0 := hf.continuous
  have hg1 := (j_smooth hg a).continuous
  have hf1 := (j_smooth hf a).continuous
  have hg2 := (j_smooth (j_smooth hg a) a).continuous
  have hf2 := (j_smooth (j_smooth hf a) a).continuous
  simp only [rankB, product, Bi.pair]
  fun_prop

theorem interchange (j k : ℕ) (c : Coeff) (a : ℝ) (W : ℕ → ℕ → ℝ → ℝ)
    (hw : ∀ m n, Continuous (W m n)) :
    pairing j k c (fun m n => ∫ x in (0:ℝ)..a, W m n x) =
      ∫ x in (0:ℝ)..a, pairing j k c (fun m n => W m n x) := by
  unfold pairing
  have h (b m n : ℕ) : Continuous (fun x => c b m n * W m n x) := continuous_const.mul (hw m n)
  have h' (b m : ℕ) : Continuous (fun x => ∑ n ∈ range (k-b+1), c b m n * W m n x) :=
    continuous_finset_sum _ fun n _ => h b m n
  have h'' (b : ℕ) : Continuous (fun x => ∑ m ∈ range (j+b+2), ∑ n ∈ range (k-b+1),
        c b m n * W m n x) := continuous_finset_sum _ fun m _ => h' b m
  rw [intervalIntegral.integral_finset_sum (fun b _ => (h'' b).intervalIntegrable _ _)]
  refine sum_congr rfl fun b _ => ?_
  rw [intervalIntegral.integral_finset_sum (fun m _ => (h' b m).intervalIntegrable _ _)]
  refine sum_congr rfl fun m _ => ?_
  rw [intervalIntegral.integral_finset_sum (fun n _ => (h b m n).intervalIntegrable _ _)]
  exact sum_congr rfl fun n _ => (intervalIntegral.integral_const_mul _ _).symm

def actual (K T : ℝ) (q j k : ℕ) : Coeff := fun b m n =>
  uvCoeff j k b m n T (jet (arch K q T)) (jet (stripped q T))

theorem action_limit {T K : ℕ → ℝ} {q : ℕ → ℕ}
    (st : StirlingRatio) (hk : Tendsto K atTop atTop)
    (he : ∀ᶠ r in atTop, 0 < q r ∧ T r = Real.log (K r * q r))
    (j k : ℕ) {f g : ℝ → ℝ} (a : ℝ) (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    {W : ℕ → ℕ → ℕ → ℝ}
    (hw : ∀ m n, Tendsto (fun r => W r m n) atTop (𝓝 (coeffTest a g f m n))) :
    Tendsto (fun r => pairing j k (actual (K r) (T r) (q r) j k) (W r)) atTop
      (𝓝 (action a j k g f)) := by
  obtain ⟨ht,hF,hG⟩ := factors_limit st hk he
  have h := pairing_limit ht hF hG j k hw
  rw [show pairing j k (limitCoeff j k) (coeffTest a g f) = action a j k g f by
    rw [show coeffTest a g f = fun m n => ∫ x in (0:ℝ)..a, (rankB a g f x).pair (power m n)
      from rfl,interchange j k _ a _ (test_cont a hg hf)]
    simp_rw [limit_action]
    rfl] at h
  exact h

end QuadraticTwists.DiffTrace
