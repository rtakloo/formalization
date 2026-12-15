import QuadraticTwists.DiffTraceTaylor

/-! Differentiating the incomplete zeta pole in §21.1. We track the
actual complex derivative on the punctured disc and the full Taylor
coefficients of its regularization. -/
noncomputable section
namespace QuadraticTwists.DiffTrace
open Finset Filter Topology

theorem id_coeff (n : ℕ) : coeff id n = (if n = 1 then 1 else 0) := by
  cases n with
  | zero => simp [coeff]
  | succ n =>
    rw [coeff,iteratedDeriv_succ',deriv_id']
    have he (i : ℕ) : iteratedDeriv (i+1) (fun _ : ℂ => (1:ℂ)) = fun _ => 0 := by
      induction i with
      | zero => ext; simp [iteratedDeriv_succ]
      | succ i ih => rw [iteratedDeriv_succ,ih]; ext; simp
    cases n <;> simp [he]

theorem times_z {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    coeff (fun z => z*f z) (n+1) = coeff f n := by
  refine (coeff_mul (n+1) (show AnalyticAt ℂ id 0 from analyticAt_id) hf).trans ?_
  simp [id_coeff,ite_mul]

theorem euler_coeff {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    coeff (fun z => z * deriv f z) n = n * coeff f n := by
  cases n with
  | zero => simp [coeff]
  | succ n => rw [times_z hf.deriv,shift_coeff]

def lift (G : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => G
  | b+1 => fun z => ((b:ℂ)+1) * lift G b z - z*deriv (lift G b) z

theorem lift_analytic {G : ℂ → ℂ} {z : ℂ} (hG : AnalyticAt ℂ G z) (b : ℕ) :
    AnalyticAt ℂ (lift G b) z := by
  induction b with
  | zero => exact hG
  | succ b ih =>
    rw [lift]
    exact (analyticAt_const.mul ih).sub (analyticAt_id.mul ih.deriv)

theorem lift_coeff {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) (b n : ℕ) :
    coeff (lift G b) n = coeff G n * ∏ m ∈ range b, ((m:ℂ)+1-n) := by
  induction b with
  | zero => simp [lift]
  | succ b ih =>
    have hd := lift_analytic hG b
    have h1 : AnalyticAt ℂ (fun z => ((b:ℂ)+1)*lift G b z) 0 := analyticAt_const.mul hd
    have h2 : AnalyticAt ℂ (fun z => z*deriv (lift G b) z) 0 := analyticAt_id.mul hd.deriv
    have he : coeff (lift G (b+1)) n =
        ((b:ℂ)+1)*coeff (lift G b) n - coeff (fun z => z*deriv (lift G b) z) n := by
      unfold coeff
      erw [lift,iteratedDeriv_sub (n:=n) h1.contDiffAt h2.contDiffAt,
        iteratedDeriv_const_mul hd.contDiffAt,sub_div,mul_div_assoc]
    rw [he,euler_coeff hd,ih,prod_range_succ]; ring

theorem lift_identity {G : ℂ → ℂ} (hG : Differentiable ℂ G) (b : ℕ)
    {z : ℂ} (hz : z ≠ 0) :
    lift G b z / z^(b+1) =
      (-1:ℂ)^b * iteratedDeriv b (fun w => G w/w) z := by
  induction b generalizing z with
  | zero => simp [lift]
  | succ b ih =>
    have hd := (lift_analytic (hG.analyticAt z) b).differentiableAt
    have he : iteratedDeriv b (fun w => G w/w) =ᶠ[𝓝 z]
        fun w => (-1:ℂ)^b * (lift G b w / w^(b+1)) := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      rw [ih hw,← mul_assoc,← mul_pow]; norm_num
    have hq := hd.hasDerivAt.div ((hasDerivAt_id' z).pow (b+1)) (pow_ne_zero _ hz)
    rw [iteratedDeriv_succ,he.deriv_eq,(hq.const_mul ((-1:ℂ)^b)).deriv,lift,pow_succ (-1:ℂ)]
    simp only [Nat.cast_succ,Nat.add_sub_cancel,mul_one,pow_succ z]
    field_simp
    ring_nf; rw [show (-1:ℂ)^(b*2) = 1 by rw [mul_comm b,pow_mul]; norm_num]; ring

theorem lifted_jet {T : ℝ} (ht : 0 < T) (q b n : ℕ) :
    coeff (lift (stripped q T) b) n =
      (differentiated b (jet (stripped q T)) n : ℂ) := by
  rw [lift_coeff ((stripped_diff _ _).analyticAt _),differentiated,Complex.ofReal_mul,
    stripped_real ht,Complex.ofReal_prod]
  simp only [coeff,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_natCast]

theorem lifted_pole {T : ℝ} (ht : 0 < T) (q b : ℕ) {z : ℂ} (hz : z ≠ 0) :
    lift (stripped q T) b z / z^(b+1) =
      (-1:ℂ)^b * iteratedDeriv b (fun w => incomplete q (1+w/T) /
        (Exceptions.PairEuler.cQ q.primeFactors * T)) z := by
  rw [lift_identity (stripped_diff _ _) b hz]
  have he : (fun w => stripped q T w / w) =ᶠ[𝓝 z]
      (fun w => incomplete q (1+w/T) / (Exceptions.PairEuler.cQ q.primeFactors * T)) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    rw [normalized ht.ne' q hw,div_right_comm,mul_div_cancel_left₀ _ hw]
  rw [he.iteratedDeriv_eq b]

end QuadraticTwists.DiffTrace
