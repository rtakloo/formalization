import QuadraticTwists.RankDiagonalSum

/-!
# The diagonal series of §21.1 on the vertical line

Each summand of the diagonal is the vertical integral of the
differentiated kernel against one term of the Dirichlet series of the
residues prime to the conductor.  Summing over the residue at a fixed
height on the line `Re z = 2` produces the logarithmic L-series, which
the previous step identified with the Laurent tower of `Z_q`.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankDiagonalLine
open Complex LSeries Filter Topology Real MeasureTheory
open scoped Classical
open Arithmetic.RankDiagonalZeta Arithmetic.RankDiagonalSum
open Arithmetic.DiagonalMellin MellinBounds Sieve
open Arithmetic.Joint.LogTilt.RankProfile

variable (J : Instance) (j b u : ℕ)

/-- The differentiated kernel at the first divisor alone. -/
def kernelAt (t : ℝ) : ℂ := DiffTrace.twisted J (T J) j 2 0 (Real.log (u:ℝ)) t

/-- One summand of the diagonal, factored on the line. -/
def dpacket (m : ℕ) (t : ℝ) : ℂ :=
  kernelAt J j u t * (((Real.log m / T J)^b : ℝ):ℂ) *
    LSeries.term (unitCoeff J.D.q) (1 + line 2 t) m

/-- The factored summand is the kernel at the product of the divisors. -/
theorem dpacket_eq (hu : 0 < u) {m : ℕ} (hm : m ≠ 0) (t : ℝ) :
    dpacket J j b u m t =
      DiffTrace.twisted J (T J) j 2 0 (Real.log ((u*m : ℕ):ℝ)) t *
        ((((Real.log m / T J)^b * unitReal J.D.q m / m : ℝ)):ℂ) := by
  have hu' : (0:ℝ) < u := by exact_mod_cast hu
  have hm' : (0:ℝ) < m := by
    have : 0 < m := Nat.pos_of_ne_zero hm
    exact_mod_cast this
  have hmc : ((m:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hlog : Real.log ((u*m : ℕ):ℝ) = Real.log u + Real.log m := by
    push_cast
    exact Real.log_mul hu'.ne' hm'.ne'
  rw [dpacket,kernelAt,DiffTrace.twisted,DiffTrace.twisted,SmoothMellin.scaled,
    SmoothMellin.scaled,hlog,LSeries.term_of_ne_zero hm,unitCoeff,unitReal]
  have hexp : Complex.exp (-line 2 t * ((Real.log u + Real.log m : ℝ):ℂ)) =
      Complex.exp (-line 2 t * ((Real.log u : ℝ):ℂ)) *
        Complex.exp (-line 2 t * ((Real.log m : ℝ):ℂ)) := by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  have hpow : ((m:ℕ):ℂ)^(1 + line 2 t) =
      ((m:ℝ):ℂ) * Complex.exp (line 2 t * ((Real.log m : ℝ):ℂ)) := by
    rw [Complex.cpow_add _ _ hmc,Complex.cpow_one,
      Complex.cpow_def_of_ne_zero hmc,show ((m:ℕ):ℂ) = ((m:ℝ):ℂ) by push_cast; rfl,
      ← Complex.ofReal_log hm'.le]
    ring_nf
  rw [hexp,hpow]
  have hne : Complex.exp (line 2 t * ((Real.log m : ℝ):ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hinv : Complex.exp (-line 2 t * ((Real.log m : ℝ):ℂ)) =
      (Complex.exp (line 2 t * ((Real.log m : ℝ):ℂ)))⁻¹ := by
    rw [← Complex.exp_neg]
    ring_nf
  rw [hinv]
  split
  · push_cast
    field_simp
    ring
  · push_cast
    simp

/-- **The residues sum to the logarithmic L-series.** -/
theorem dpacket_sum (hT : 0 < T J) (t : ℝ) :
    HasSum (fun m => dpacket J j b u m t)
      (kernelAt J j u t * ((1/(T J:ℂ))^b *
        LSeries (logMul^[b] (unitCoeff J.D.q)) (1 + line 2 t))) := by
  have hre : abscissaOfAbsConv (logMul^[b] (unitCoeff J.D.q)) < (1 + line 2 t).re := by
    rw [absicssaOfAbsConv_logPowMul]
    refine lt_of_le_of_lt (abscissa_le _) ?_
    have h3 : ((1:ℝ):EReal) < (((1 + line 2 t).re : ℝ):EReal) := by
      rw [Complex.add_re,line_re]
      exact_mod_cast (by norm_num : (1:ℝ) < 1 + 2)
    simpa using h3
  have hs := (LSeriesSummable_of_abscissaOfAbsConv_lt_re hre).hasSum
  have hT' : (T J:ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  refine ((hs.mul_left ((1/(T J:ℂ))^b)).mul_left (kernelAt J j u t)).congr_fun fun m => ?_
  rw [dpacket]
  by_cases hm : m = 0
  · simp [hm,LSeries.term]
  rw [LSeries.term_of_ne_zero hm,LSeries.term_of_ne_zero hm,iterate_logMul]
  push_cast
  field_simp
  ring

/-- The majorant of the summands, uniform along the line. -/
def dmajor (m : ℕ) : ℝ :=
  |(Real.log m / T J)^b| * ‖LSeries.term (unitCoeff J.D.q) (1 + line 2 0) m‖

theorem dpacket_norm (m : ℕ) (t : ℝ) :
    ‖dpacket J j b u m t‖ = ‖kernelAt J j u t‖ * dmajor J b m := by
  simp only [dpacket,dmajor,norm_mul,LSeries.norm_term_eq,Complex.add_re,line_re,
    Complex.norm_real,Real.norm_eq_abs]
  ring

theorem dmajor_summable (hT : 1 ≤ T J) : Summable (dmajor J b) := by
  have hT' : (0:ℝ) < T J := by linarith
  have hb : ∀ m : ℕ, dmajor J b m ≤
      (1/(T J)^b) * ((Real.log m)^b * unitReal J.D.q m / (m:ℝ)^2) := by
    intro m
    by_cases hm : m = 0
    · simp [dmajor,hm,LSeries.term]
    have h1 : (1:ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    have hmp : (0:ℝ) < m := by linarith
    have hlog : 0 ≤ Real.log m := Real.log_nonneg h1
    have hnorm : ‖LSeries.term (unitCoeff J.D.q) (1 + line 2 0) m‖
        = unitReal J.D.q m / (m:ℝ)^3 := by
      rw [LSeries.norm_term_eq,if_neg hm,Complex.add_re,line_re,Complex.one_re,
        unitCoeff,unitReal]
      have h3 : (m:ℝ)^((1:ℝ)+2) = (m:ℝ)^3 := by
        rw [show (1:ℝ)+2 = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      rw [h3]
      split <;> simp
    rw [dmajor,hnorm,abs_pow,abs_div,abs_of_pos hT',abs_of_nonneg hlog,div_pow]
    have heq : (Real.log m)^b/(T J)^b * (unitReal J.D.q m / (m:ℝ)^3)
        = (1/(T J)^b) * ((Real.log m)^b * unitReal J.D.q m / (m:ℝ)^2) / (m:ℝ) := by
      field_simp
      exact Or.inl (by ring)
    rw [heq]
    exact div_le_self (mul_nonneg (by positivity) (log_term_nonneg _ _ _)) h1
  refine Summable.of_nonneg_of_le (fun m => ?_) hb ((log_summable J.D.q b).mul_left _)
  rw [dmajor]
  positivity

theorem dpacket_integrable (hT : 1 ≤ T J) (m : ℕ) :
    Integrable (dpacket J j b u m) := by
  have hk : Integrable (kernelAt J j u) :=
    DiffTrace.twisted_int J hT (by
        rw [abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by linarith : (0:ℝ) < T J)]
        nlinarith) (by linarith [MellinBounds.ell_pos J]) j 0 (Real.log (u:ℝ))
  have hc : Continuous (fun t => LSeries.term (unitCoeff J.D.q) (1+line 2 t) m) := by
    by_cases hm : m = 0
    · simp [hm,continuous_const]
    · simp_rw [LSeries.term_of_ne_zero hm,Complex.cpow_def_of_ne_zero
        (Nat.cast_ne_zero.mpr hm : (m:ℂ) ≠ 0),line]
      exact Continuous.div continuous_const (by fun_prop) (fun _ => Complex.exp_ne_zero _)
  refine (hk.norm.mul_const (dmajor J b m)).mono'
    ((hk.aestronglyMeasurable.mul aestronglyMeasurable_const).mul hc.aestronglyMeasurable)
    (Eventually.of_forall fun t => ?_)
  rw [dpacket_norm]

/-- The integral of one factored summand is the summand of the diagonal. -/
theorem dpacket_integral (hu : 0 < u) (m : ℕ) :
    (∫ t : ℝ, dpacket J j b u m t).re = dterm J j b u m := by
  by_cases hm : m = 0
  · simp [hm,dpacket,LSeries.term,dterm]
  rw [funext (dpacket_eq J j b u hu hm),integral_mul_const]
  have hv : (∫ t : ℝ, DiffTrace.twisted J (T J) j 2 0 (Real.log ((u*m : ℕ):ℝ)) t)
      = DiffTrace.vertical J (T J) j 2 0 (Real.log ((u*m : ℕ):ℝ)) := rfl
  rw [hv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have hw : (DiffTrace.vertical J (T J) j 2 0 (Real.log ((u*m : ℕ):ℝ))).re
      = RankKernel.V J j ((u*m : ℕ):ℝ) := rfl
  rw [hw,dterm,unitReal]
  split
  · ring
  · simp

/-- **The diagonal series is the vertical integral of the kernel against
the logarithmic L-series.** -/
theorem sum_line (hT : 1 ≤ T J) (hu : 0 < u) :
    HasSum (dterm J j b u)
      ((∫ t : ℝ, kernelAt J j u t * ((1/(T J:ℂ))^b *
        LSeries (logMul^[b] (unitCoeff J.D.q)) (1 + line 2 t))).re) := by
  have hT' : (0:ℝ) < T J := by linarith
  have hk : Integrable (kernelAt J j u) :=
    DiffTrace.twisted_int J hT (by
        rw [abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by linarith : (0:ℝ) < T J)]
        nlinarith) (by linarith [MellinBounds.ell_pos J]) j 0 (Real.log (u:ℝ))
  have hs : Summable (fun m => ∫ t : ℝ, ‖dpacket J j b u m t‖) := by
    simp_rw [dpacket_norm,integral_mul_const]
    exact (dmajor_summable J b hT).mul_left _
  have H := hasSum_integral_of_summable_integral_norm (dpacket_integrable J j b u hT) hs
  simp_rw [(dpacket_sum J j b u hT' _).tsum_eq] at H
  have Hre := Complex.reCLM.hasSum H
  refine Hre.congr_fun fun m => ?_
  simpa only [Complex.reCLM_apply,Function.comp_apply] using
    (dpacket_integral J j b u hu m).symm

end QuadraticTwists.Arithmetic.RankDiagonalLine
