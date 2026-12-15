import QuadraticTwists.RankFirstShift

/-! # The differentiated symmetric approximate functional equation
The bound for the multiplier is used before interchanging the
Dirichlet expansion and the contour integral.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankFirst
open MeasureTheory Filter Topology Sieve TraceError DiffTrace MellinBounds
open Joint.LogTilt.RankProfile Functional

variable (J : Instance) (j : ℕ)

def modified (t : ℝ) := modifier (T J) j (s t) * kernel J t

theorem modified_integrable (ht : 1 ≤ T J) : Integrable (modified J j) := by
  have ha : 1 / T J ≤ |(2:ℝ)| := by
    rw [abs_of_pos (by norm_num),div_le_iff₀ (by linarith)]
    linarith
  have hc : Continuous (fun t => modifier (T J) j (s t)) := by
    simpa only [s,line,Complex.ofReal_ofNat] using
      modifier_cont (T J) j (by norm_num : (2:ℝ) ≠ 0)
  exact ((integrable_kernel J).norm.const_mul (cap j)).mono'
    (hc.aestronglyMeasurable.mul (integrable_kernel J).aestronglyMeasurable)
    (Eventually.of_forall fun t => by
      rw [modified,norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [s,line,Complex.ofReal_ofNat] using line_modifier ht ha j t)

def summand (i : Fin J.F.d) (n : ℕ) (t : ℝ) :=
  modified J j t * LSeries.term (coefficients J.F J.D i) (J.F.halfWeight + s t) n

theorem terms (i : Fin J.F.d) (h : Completion J i) (t : ℝ) :
    HasSum (fun n => summand J j i n t) (H (T J) j (s t) * h.F (s t)) := by
  rw [h.right (s t) (by rw [s_re]; positivity)]
  have hs := J.X.series i (J.F.halfWeight + s t) (by
    rw [Complex.add_re,Complex.natCast_re,s_re]; linarith)
  unfold LSeriesHasSum at hs
  simpa only [kernel,summand,modified,H,factorAt,Instance.completed,mul_assoc]
    using hs.mul_left (modified J j t)

theorem term_norm (i : Fin J.F.d) (n : ℕ) (t : ℝ) :
    ‖summand J j i n t‖ = ‖modified J j t‖ * ‖major J i n‖ := by
  simp only [summand,major,norm_mul,LSeries.norm_term_eq,Complex.add_re,s_re]

theorem integrate (i : Fin J.F.d) (h : Completion J i)
    (hk : Integrable (modified J j)) :
    HasSum (fun n => ∫ t : ℝ, summand J j i n t) (integral J j h.F) := by
  have hi (n : ℕ) : Integrable (summand J j i n) := by
    have hc : Continuous (fun t => LSeries.term (coefficients J.F J.D i)
        (J.F.halfWeight + s t) n) := by
      by_cases hn : n = 0
      · simp [hn,continuous_const]
      · simp_rw [LSeries.term_of_ne_zero hn,Complex.cpow_def_of_ne_zero
          (Nat.cast_ne_zero.mpr hn : (n:ℂ) ≠ 0),s]
        apply Continuous.div
        · exact continuous_const
        · fun_prop
        · exact fun _ => Complex.exp_ne_zero _
    exact (hk.norm.mul_const ‖major J i n‖).mono'
      (hk.aestronglyMeasurable.mul hc.aestronglyMeasurable)
      (Eventually.of_forall fun t => (term_norm J j i n t).le)
  have hu : Summable (major J i) :=
    (J.X.series i _ (by rw [Complex.add_re,Complex.natCast_re,s_re]; linarith)).summable
  have hs : Summable (fun n => ∫ t : ℝ, ‖summand J j i n t‖) := by
    simp_rw [term_norm,integral_mul_const]
    exact hu.norm.mul_left _
  have H := hasSum_integral_of_summable_integral_norm hi hs
  simp_rw [(terms J j i h _).tsum_eq] at H
  exact H

theorem integrated (i : Fin J.F.d) (n : ℕ) (hn : n ≠ 0) :
    (∫ t : ℝ, summand J j i n t) =
    DiffTrace.vertical J (T J) j 2 0 (Real.log n) *
      LSeries.term (coefficients J.F J.D i) J.F.halfWeight n := by
  rw [DiffTrace.vertical,← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have h (z : ℂ) : Complex.exp (-z * (Real.log (n:ℝ):ℂ)) = ((n:ℂ)^z)⁻¹ := by
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
      Complex.ofReal_log (Nat.cast_nonneg n),Complex.ofReal_natCast,neg_mul,mul_comm,Complex.exp_neg]
  rw [summand,LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn,
    Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn)]
  simp only [modified,twisted,SmoothMellin.scaled,SmoothMellin.raw,h,MellinBounds.factor]
  simp [line,s,kernel,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

theorem afe (ht : 1 ≤ T J) (hsgn : sign J.F J.D = (-1:ℂ)^j) (hs : GaussianShift)
    (hL : Lau) (hc : Functional.RealCoefficients J) (i : Fin J.F.d) :
    HasSum (fun n => coeffV J (fun m => DiffTrace.weighted J (T J) j 2 m) n * eigen J.F i n)
      (value J j i) := by
  obtain ⟨L⟩ := hL J i
  have hu := (integrate J j i L (modified_integrable J j ht)).mul_left 2
  rw [double L j hsgn hs] at hu
  apply (Complex.reCLM.hasSum hu).congr_fun
  intro n
  by_cases hn : n = 0
  · simp [hn,summand,coeffV,alpha]
  rw [integrated J j i n hn,normalize J i hc]
  simp [coeffV,DiffTrace.weighted]
  ring

end QuadraticTwists.Arithmetic.RankFirst
