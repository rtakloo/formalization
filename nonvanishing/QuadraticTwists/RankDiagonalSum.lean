import QuadraticTwists.RankDiagonalZeta
import QuadraticTwists.RankKernel

/-!
# The diagonal series of §21.1 converges

The diagonal of the mixed trace is, after expanding the residue
polynomial of the second weight, a sum of the series
`Σ_{(m,q)=1} V_j(um)(log m/T)^b/m`.  Here those series are shown to
converge absolutely, by comparison with the L-series of the `b`-th power
of the logarithm over the residues prime to the conductor, whose
abscissa of absolute convergence is one; the quadratic decay of the
differentiated weight supplies the two remaining powers of `m`.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankDiagonalSum
open Complex LSeries Filter Topology Real
open scoped Classical
open Arithmetic.RankDiagonalZeta Arithmetic.DiagonalMellin Sieve
open Arithmetic.Joint.LogTilt.RankProfile

/-- The `b`-th iterate of multiplication by the logarithm. -/
theorem iterate_logMul (f : ℕ → ℂ) (b n : ℕ) :
    logMul^[b] f n = (Real.log n:ℂ)^b * f n := by
  induction b generalizing f with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ',Function.comp_apply,logMul,ih]
    push_cast
    ring

/-- The indicator of the residues prime to the conductor. -/
def unitReal (q m : ℕ) : ℝ := if IsUnit (m : ZMod q) then 1 else 0

theorem unitReal_nonneg (q m : ℕ) : 0 ≤ unitReal q m := by
  unfold unitReal; split <;> norm_num

theorem unitReal_le_one (q m : ℕ) : unitReal q m ≤ 1 := by
  unfold unitReal; split <;> norm_num

/-- Each summand of that series is nonnegative. -/
theorem log_term_nonneg (q b m : ℕ) :
    0 ≤ (Real.log m)^b * unitReal q m / (m:ℝ)^2 := by
  have h : 0 ≤ Real.log m := by
    rcases Nat.eq_zero_or_pos m with h|h
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast h)
  have h1 := unitReal_nonneg q m
  positivity

/-- **The logarithmic series over the residues prime to `q`.** -/
theorem log_summable (q b : ℕ) :
    Summable (fun m : ℕ => (Real.log m)^b * unitReal q m / (m:ℝ)^2) := by
  have habs : abscissaOfAbsConv (logMul^[b] (unitCoeff q)) < (2:ℂ).re := by
    rw [absicssaOfAbsConv_logPowMul]
    refine lt_of_le_of_lt (abscissa_le q) ?_
    have h2 : ((1:ℝ):EReal) < ((2:ℝ):EReal) := by exact_mod_cast (by norm_num : (1:ℝ) < 2)
    simpa using h2
  have hs := LSeriesSummable_of_abscissaOfAbsConv_lt_re habs
  rw [← Complex.summable_ofReal]
  refine hs.congr fun m => ?_
  by_cases hm : m = 0
  · simp [hm,LSeries.term]
  rw [LSeries.term_of_ne_zero hm,iterate_logMul]
  have hc : ((m:ℂ))^(2:ℂ) = (((m:ℝ)^2 : ℝ):ℂ) := by
    rw [show (2:ℂ) = ((2:ℕ):ℂ) by norm_num,Complex.cpow_natCast]
    push_cast
    ring
  rw [hc,unitCoeff,unitReal]
  push_cast
  split <;> simp

variable (J : Instance) (j b u : ℕ)

/-- One summand of the diagonal series. -/
def dterm (m : ℕ) : ℝ :=
  if IsUnit (m : ZMod J.D.q) then
    RankKernel.V J j ((u*m : ℕ):ℝ) * (Real.log m / T J)^b / m else 0

/-- **The diagonal series converges absolutely.**  The quadratic decay of
the differentiated weight supplies two powers of `m`, and the series of
the logarithm over the residues prime to the conductor supplies the
third. -/
theorem dterm_summable (hgs : DiffTrace.GaussianShift) (hT : 1 ≤ T J)
    (hell : 2 ≤ MellinBounds.ell J) (hu : 0 < u) :
    Summable fun m => |dterm J j b u m| := by
  obtain ⟨M,hM0,hM⟩ := RankKernel.V_far hgs J hT (m := 2) (by norm_num)
    (by exact_mod_cast hell) j
  have hu' : (0:ℝ) < u := by exact_mod_cast hu
  have hT' : (0:ℝ) < T J := by linarith
  have hb : ∀ m : ℕ, |dterm J j b u m| ≤
      (M / (u:ℝ)^2 / (T J)^b) * ((Real.log m)^b * unitReal J.D.q m / (m:ℝ)^2) := by
    intro m
    by_cases hm : IsUnit (m : ZMod J.D.q)
    · by_cases hm0 : m = 0
      · rw [dterm,if_pos hm,hm0]
        simp
      have h1 : (1:ℝ) ≤ m := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
      have hmp : (0:ℝ) < m := by linarith
      have hlog : 0 ≤ Real.log m := Real.log_nonneg h1
      have hcast : ((u*m : ℕ):ℝ) = (u:ℝ)*(m:ℝ) := by push_cast; ring
      have hv : |RankKernel.V J j ((u:ℝ)*(m:ℝ))| ≤ M / ((u:ℝ)^2*(m:ℝ)^2) := by
        have h := hM ((u:ℝ)*(m:ℝ)) (by positivity)
        rw [Real.rpow_neg (by positivity),Real.rpow_natCast] at h
        refine h.trans_eq ?_
        rw [mul_pow]
        field_simp
      have hm' : (m:ℝ) ≠ 0 := hmp.ne'
      have hu'' : (u:ℝ) ≠ 0 := hu'.ne'
      have hTb : (T J)^b ≠ 0 := (pow_pos hT' b).ne'
      have hc0 : (0:ℝ) ≤ (Real.log m)^b/(T J)^b :=
        div_nonneg (pow_nonneg hlog b) (by positivity)
      rw [dterm,hcast,if_pos hm,unitReal,if_pos hm,mul_one,abs_div,abs_mul,
        abs_of_pos hmp,abs_pow,abs_div,abs_of_pos hT',abs_of_nonneg hlog,div_pow]
      have hstep : |RankKernel.V J j ((u:ℝ)*(m:ℝ))| * ((Real.log m)^b/(T J)^b) / (m:ℝ)
          ≤ M / ((u:ℝ)^2*(m:ℝ)^2) * ((Real.log m)^b/(T J)^b) / (m:ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv hc0) hmp.le
      refine hstep.trans ?_
      have heq : M / ((u:ℝ)^2*(m:ℝ)^2) * ((Real.log m)^b/(T J)^b) / (m:ℝ)
          = (M / (u:ℝ)^2 / (T J)^b) * ((Real.log m)^b / (m:ℝ)^2) / (m:ℝ) := by
        field_simp
        exact Or.inl (Or.inl (by ring))
      rw [heq]
      exact div_le_self (mul_nonneg (by positivity) (by positivity)) h1
    · rw [dterm,if_neg hm,abs_zero]
      exact mul_nonneg (by positivity) (log_term_nonneg _ _ _)
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hb ?_
  exact (log_summable J.D.q b).mul_left _

end QuadraticTwists.Arithmetic.RankDiagonalSum
