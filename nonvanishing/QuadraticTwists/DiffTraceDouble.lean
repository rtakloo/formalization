import QuadraticTwists.DiffTraceWave
import QuadraticTwists.DiffTraceFirst

/-! §21.1, exact complex coefficients of the second residue. -/
noncomputable section
namespace QuadraticTwists.DiffTrace
open Finset Arithmetic

theorem rescaled_H {T : ℝ} (ht : 0 < T) (j : ℕ) {z : ℂ} (hz : z ≠ 0) :
    H T j (z/T) / T = j.factorial * normalizedH T j z / (2*Real.pi*z^(j+1)) := by
  have hT : (T:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have he : ∑ h ∈ range (j/2+1), numerator T j h * (z/T)^(2*h) =
      ((j.factorial:ℂ)/(T:ℂ)^j)*truncation j (z/T) := by
    simp only [numerator,truncation,mul_assoc,mul_sum]
  rw [H,← even_eq T j (div_ne_zero hz hT),evenKernel,he,Functional.g,normalizedH,
    Pi.mul_apply,gaussian,show (T:ℂ)⁻¹*z = z/T by ring,div_pow,pow_succ z]
  field_simp; ring_nf; rw [mul_inv_cancel_right₀ hT]

def numeratorD (K T : ℝ) (q j b : ℕ) :=
  (normalizedH T j * arch K q T) * lift (stripped q T) b

theorem D_analytic {K T : ℝ} (hk : 2 < K) (ht : 1 ≤ T) (q j b : ℕ) :
    AnalyticAt ℂ (numeratorD K T q j b) 0 :=
  ((H_analytic T j).mul ((arch_diff hk ht).analyticAt
    (Metric.ball_mem_nhds _ (by norm_num)))).mul
    (lift_analytic ((stripped_diff _ _).analyticAt _) b)

theorem D_coeff {K T : ℝ} (hk : 2 < K) (ht : 1 ≤ T) (q j b n : ℕ) :
    coeff (numeratorD K T q j b) n =
      (regular T j b (jet (arch K q T)) (jet (stripped q T)) n : ℂ) := by
  have hd : AnalyticAt ℂ (arch K q T) 0 :=
    (arch_diff hk ht).analyticAt (Metric.ball_mem_nhds _ (by norm_num))
  have he (m : ℕ) : coeff (normalizedH T j * arch K q T) m =
      (convolution (wave T j) (jet (arch K q T)) m : ℂ) := by
    rw [coeff_mul _ (H_analytic _ _) hd,convolution,Complex.ofReal_sum]
    exact sum_congr rfl fun i _ => by rw [H_coeff,Complex.ofReal_mul,arch_real hk ht]; rfl
  rw [numeratorD,coeff_mul _ ((H_analytic _ _).mul hd)
    (lift_analytic ((stripped_diff _ _).analyticAt _) b),regular,convolution,Complex.ofReal_sum]
  exact sum_congr rfl fun i _ => by rw [he,lifted_jet (by linarith : 0 < T),Complex.ofReal_mul]

theorem D_integrand {T : ℝ} (ht : 0 < T) (K : ℝ) (q j b : ℕ) {z : ℂ} (hz : z ≠ 0) :
    H T j (z/T) / T * arch K q T z *
      ((-1:ℂ)^b * iteratedDeriv b (fun w => incomplete q (1+w/T) /
        (Exceptions.PairEuler.cQ q.primeFactors * T)) z) =
      j.factorial * numeratorD K T q j b z / (2*Real.pi*z^(j+b+2)) := by
  rw [rescaled_H ht _ hz,← lifted_pole ht q b hz,numeratorD,Pi.mul_apply,Pi.mul_apply,
    show j+b+2 = (j+1)+(b+1) by omega,pow_add z (j+1)]
  ring

def twistExp (u : ℝ) (z : ℂ) := Complex.exp ((-u:ℝ)*z)

theorem twist_series {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (u : ℝ) (d : ℕ) :
    coeff (f * twistExp u) d =
      ∑ m ∈ range (d+1), coeff f (d-m) * (ec (-1) m:ℂ) * (u:ℂ)^m := by
  rw [coeff_mul _ hf (by unfold twistExp; fun_prop),← sum_range_reflect]
  refine sum_congr rfl fun m hm => ?_
  have := mem_range.mp hm
  rw [show d+1-1-m = d-m by omega,show d-(d-m) = m by omega]
  unfold twistExp
  rw [exp_coeff,show -u = -1*u by ring]
  simp only [ec,mul_pow]; push_cast; ring

theorem B_split {K T q : ℝ} (hk : 2 < K) (ht : 1 ≤ T) (k : ℕ) (v y : ℝ) :
    (residue k (jet (arch K q T)) (v+y):ℂ) =
      ∑ b ∈ range (k+1), k.factorial * coeff (arch K q T * twistExp v) (k-b) *
        (ec (-1) b:ℂ) * (y:ℂ)^b := by
  have hd : AnalyticAt ℂ (arch K q T) 0 :=
    (arch_diff hk ht).analyticAt (Metric.ball_mem_nhds _ (by norm_num))
  have he : arch K q T * twistExp (v+y) = (arch K q T * twistExp v) * twistExp y := by
    funext z
    simp only [Pi.mul_apply,twistExp,← mul_assoc]
    rw [mul_assoc,← Complex.exp_add]
    push_cast; ring_nf
  have h0 : (residue k (jet (arch K q T)) (v+y):ℂ) =
      k.factorial * coeff (arch K q T * twistExp (v+y)) k := by
    rw [residue,convolution,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum,
      coeff_mul _ hd (by unfold twistExp; fun_prop)]
    congr 1
    refine sum_congr rfl fun m _ => ?_
    unfold twistExp
    rw [Complex.ofReal_mul,arch_real hk ht,exp_coeff]; rfl
  rw [h0,he,twist_series (hd.mul (by unfold twistExp; fun_prop)),Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- Exact polynomial for the normalized second residue, using the
coefficient at order j+b+1 of each regular numerator. -/
theorem double_eq {K T : ℝ} (hk : 2 < K) (ht : 1 ≤ T) (q j k : ℕ) (u v : ℝ) :
    (pairing j k (actual K T q j k) (fun m n => u^m*v^n):ℂ) =
      ∑ b ∈ range (k+1), (j.factorial:ℂ) *
        coeff (numeratorD K T q j b * twistExp u) (j+b+1) *
        ((k.factorial:ℂ)*coeff (arch K q T * twistExp v) (k-b)*(ec (-1) b:ℂ)) := by
  have hd : AnalyticAt ℂ (arch K q T) 0 :=
    (arch_diff hk ht).analyticAt (Metric.ball_mem_nhds _ (by norm_num))
  rw [pairing,Complex.ofReal_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [twist_series (D_analytic hk ht _ _ _),twist_series hd,Complex.ofReal_sum,
    Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [D_coeff hk ht,Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun n _ => ?_
  unfold actual uvCoeff
  simp only [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow,
    arch_real hk ht,coeff]
  ring

end QuadraticTwists.DiffTrace
