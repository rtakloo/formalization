import QuadraticTwists.Complement
import QuadraticTwists.RankFirstAFE

/-!
# Complementary Bessel integral at the zero frequency, §21.1

The §5 computation of `Complement` is repeated with the differentiated
kernel, that is with the pole factor `modifier` inserted on the line of
real part two.  The Mellin transform of `J_ν` is the same classical
input `Complement.DLMF`, and the Bessel estimates of `Complement` are
reused verbatim, since they do not involve the weight.  Two things
change.  The contour shift from the line of real part two to the line of
real part minus two now passes a pole of order `j+1` at the origin, so
the residue is the polynomial `DiffTrace.B` of the manuscript instead of
the constant one; and the pole factor is even up to the sign `(-1)^j`,
which therefore appears in the identity.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankComplement

open Real Filter MeasureTheory Set Functional MellinBounds DiffTrace
open Petersson (bessel bessel_diff order order_eq)
open Arithmetic.RankFirst Arithmetic.Joint.LogTilt.RankProfile
open Arithmetic.Complement (F DLMF)

variable (J : Instance) (j : ℕ)

/-- The differentiated Mellin weight at a real argument. -/
def Wc (y : ℝ) := ∫ u : ℝ, modified J j u * (y:ℂ)^(-s u)

def Wr (y : ℝ) := (Wc J j y).re

/-- The weight is the Gaussian line integral of the first moment with the
pole factor inserted. -/
theorem vertical_weight (y : ℝ) :
    Wc J j y = gaussianLine j (numerator (T J) j) 2 (F J y) := by
  unfold Wc gaussianLine
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [even_eq (T J) j (show line 2 t ≠ 0 from line_ne (by norm_num) t),
    modified,Arithmetic.Complement.F,kernel]
  simp only [s,line,Complex.ofReal_ofNat]
  ring

/-- The two descriptions of the weight agree: the real part of `Wc` is
the differentiated weight of the trace. -/
theorem real_part {y : ℝ} (hy : 0 < y) : Wr J j y = DiffTrace.weighted J (T J) j 2 y := by
  have he : SmoothMellin.aux J y = F J y := by
    funext z
    rw [SmoothMellin.aux,Arithmetic.Complement.F,Arithmetic.Complement.factor_unit,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
      ← Complex.ofReal_log hy.le]
    ring_nf
  rw [Wr,vertical_weight,DiffTrace.weighted,
    DiffTrace.line_aux J (T J) j (by norm_num : (2:ℝ) ≠ 0),he]

/-- The residue of the shift, as a complex number. -/
theorem shift (hs : GaussianShift) {y : ℝ} (hy : 0 < y) (h : 2 < ell J) :
    Wc J j y - gaussianLine j (numerator (T J) j) (-2) (F J y)
      = iteratedDeriv j (F J y) 0 / (T J:ℂ)^j := by
  have hl : ∀ b ∈ uIcc (2:ℝ) (-2), 0 < ell J + b := by
    intro b hb
    have he := hb.1
    rw [min_eq_right (by norm_num : (-2:ℝ) ≤ 2)] at he
    linarith
  have hd (z : ℂ) (hz : z.re ∈ uIcc (2:ℝ) (-2)) : DifferentiableAt ℂ (F J y) z := by
    have hf := factor_diff J (by decide : 0 < 1) z (hl _ hz)
    rw [show factor J 1 = factorAt J by exact funext (Arithmetic.Complement.factor_unit J)] at hf
    have hi : DifferentiableAt ℂ (fun w : ℂ => w) z := differentiableAt_id
    exact hf.mul (hi.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne')))
  have hc : ContinuousOn (fun t : ℝ => MellinBounds.envelope J 1 t * y^(-t)) (uIcc 2 (-2)) :=
    fun t ht => ((envelope_cont J (by decide : 0 < 1) (hl _ ht)).mul
      (by fun_prop (disch := positivity) :
        ContinuousAt (fun b : ℝ => y ^ (-b)) t)).continuousWithinAt
  obtain ⟨t,_,ht⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc hc
  have hu (z : ℂ) (hz : z.re ∈ uIcc (2:ℝ) (-2)) :
      ‖F J y z‖ ≤ MellinBounds.envelope J 1 t * y^(-t) := by
    rw [Arithmetic.Complement.F,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hy,Complex.neg_re,
      ← Arithmetic.Complement.factor_unit]
    exact (mul_le_mul_of_nonneg_right (factor_norm J (by decide : 0 < 1) z (hl _ hz))
      (by positivity)).trans (ht hz)
  rw [vertical_weight]
  have he := shifted hs (T J) j (by norm_num : (-2:ℝ) ≠ 0) (F J y) hd ⟨_,hu⟩
  rwa [if_pos (by norm_num : (-2:ℝ) < 0)] at he

/-- The residue of the shift is the residue polynomial of the manuscript. -/
theorem shift_B {y : ℝ} (hy : 0 < y) :
    (iteratedDeriv j (F J y) 0 / (T J:ℂ)^j).re = DiffTrace.B J (T J) j y := by
  have he : SmoothMellin.aux J y = F J y := by
    funext z
    rw [SmoothMellin.aux,Arithmetic.Complement.F,Arithmetic.Complement.factor_unit,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
      ← Complex.ofReal_log hy.le]
    ring_nf
  rw [DiffTrace.B,he]

open Arithmetic.Complement (halfScale halfScale_pos cpow_square substitution)

/-- The product integrand of the differentiated complement is the one of
§5 with the pole factor on the line of real part two. -/
def integrand (d t u : ℝ) :=
  modifier (T J) j (s u) * Arithmetic.Complement.integrand J d t u

theorem product_integrable (ht : 1 ≤ T J) {d : ℝ} (hd : 0 < d) (h : 2 < ell J) :
    Integrable (integrand J j d).uncurry
      ((volume.restrict (Ioi (0:ℝ))).prod (volume : Measure ℝ)) := by
  have hc : Continuous (fun t : ℝ => modifier (T J) j (s t)) := by
    simpa only [s,line,Complex.ofReal_ofNat] using
      modifier_cont (T J) j (by norm_num : (2:ℝ) ≠ 0)
  have ha : 1 / T J ≤ |(2:ℝ)| := by
    rw [abs_of_pos (by norm_num),div_le_iff₀ (by linarith)]
    linarith
  refine (Arithmetic.Complement.product_integrable J hd h).bdd_mul'
    (c := cap j) ((hc.comp continuous_snd).aestronglyMeasurable) ?_
  exact Eventually.of_forall fun p => by
    simpa only [s,line,Complex.ofReal_ofNat] using line_modifier ht ha j p.2

theorem at_scale {d t : ℝ} (hd : 0 < d) (htp : 0 < t) :
    (∫ u : ℝ, integrand J j d t u) = Wc J j ((d*t)^2) * bessel (order J) t := by
  unfold Wc
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [integrand,Arithmetic.Complement.integrand,modified,cpow_square (mul_pos hd htp),
    Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg hd.le htp.le]
  ring

theorem inner_transform {r : ℝ} (hr : 0 < r) (h : 2 < ell J) (H : DLMF) (u : ℝ) :
    (∫ t in Ioi (0:ℝ), integrand J j (halfScale J r) t u)
      = -(modifier (T J) j (s u) * (g (-s u) * F J r (-s u))) := by
  simp only [integrand]
  rw [integral_const_mul,Arithmetic.Complement.inner_transform J hr h H u]
  ring

/-- The pole factor is even up to the sign `(-1)^j`, so the reflected
line is the line of real part minus two with that sign. -/
theorem reflect_line (y : ℝ) :
    (∫ u : ℝ, modifier (T J) j (s u) * (g (-s u) * F J y (-s u)))
      = (-1:ℂ)^j * gaussianLine j (numerator (T J) j) (-2) (F J y) := by
  have he (t : ℝ) : -s t = line (-2) (-t) := by simp [s,line,add_comm]
  have key : ∀ u : ℝ, modifier (T J) j (s u) * (g (-s u) * F J y (-s u))
      = (-1:ℂ)^j * (evenKernel j (numerator (T J) j) (line (-2) (-u)) *
          (g (line (-2) (-u)) * F J y (line (-2) (-u)))) := by
    intro u
    have hz : s u = -(line (-2) (-u)) := by rw [← he u]; ring
    rw [even_eq (T J) j (line_ne (by norm_num : (-2:ℝ) ≠ 0) (-u))]
    nth_rewrite 1 [hz]
    rw [modifier_neg,he u]
    ring
  simp_rw [key]
  rw [integral_const_mul]
  congr 1
  exact integral_neg_eq_self (fun t => evenKernel j (numerator (T J) j) (line (-2) t) *
    (g (line (-2) t) * F J y (line (-2) t))) _

/-- **The complex form of the complement at the zero frequency.** -/
theorem transformed (hgs : GaussianShift) (ht : 1 ≤ T J) {r : ℝ} (hr : 0 < r)
    (h : 2 < ell J) (H : DLMF) :
    (∫ t in Ioi (0:ℝ), Wc J j ((halfScale J r*t)^2) * bessel (order J) t) =
      (-1:ℂ)^j * (iteratedDeriv j (F J r) 0 / (T J:ℂ)^j - Wc J j r) := by
  have hi := integral_integral_swap (f := integrand J j (halfScale J r))
    (product_integrable J j ht (halfScale_pos J hr) h)
  simp_rw [inner_transform J j hr h H,integral_neg,reflect_line J j r] at hi
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi
    (fun t htt => (at_scale J j (halfScale_pos J hr) htt).symm)) ?_
  rw [hi,← shift J j hgs hr h]
  ring

open ComplexConjugate

theorem modifier_conj (T : ℝ) (j : ℕ) (z : ℂ) :
    conj (modifier T j z) = modifier T j (conj z) := by
  simp only [modifier,map_mul,map_sum,map_div₀,map_pow,map_neg,map_one,
    Complex.conj_ofReal,map_natCast]

theorem real_weight {y : ℝ} (hy : 0 ≤ y) : ((Wr J j y : ℝ):ℂ) = Wc J j y := by
  apply Complex.conj_eq_iff_re.mp
  have hs (t : ℝ) : conj (s t) = s (-t) := by simp [s,map_ofNat]
  have hg (z : ℂ) : conj (g z) = g (conj z) := by simp [g,← Complex.exp_conj,map_ofNat]
  have he (z : ℂ) : conj ((y:ℂ)^z) = (y:ℂ)^(conj z) := by
    rw [Complex.cpow_conj _ _ (by rw [Complex.arg_ofReal_of_nonneg hy]; exact Real.pi_ne_zero.symm),
      Complex.conj_ofReal]
  have hf (z : ℂ) : conj (factorAt J z) = factorAt J (conj z) := by
    simpa only [Arithmetic.Complement.factor_unit] using factor_conj J 1 z
  rw [Wc,← integral_conj]
  simp_rw [modified,kernel,map_mul,hg,hf,modifier_conj,he,map_neg,hs]
  exact integral_neg_eq_self
    (fun t => modifier (T J) j (s t) * (g (s t) * factorAt J (s t)) * (y:ℂ)^(-s t)) _

/-- **The complex complement at the zero frequency of §21.1.** -/
theorem complex_complement (hgs : GaussianShift) (ht : 1 ≤ T J) {r : ℝ} (hr : 0 < r)
    (h : 2 < ell J) (H : DLMF) :
    (∫ y in Ioi (0:ℝ), Wc J j y * bessel (order J) (4*π*√(r*y)/J.D.q) / (√y:ℝ)) =
      ((J.D.q/(2*π*√r):ℝ):ℂ) *
        ((-1:ℂ)^j * (iteratedDeriv j (F J r) 0 / (T J:ℂ)^j - Wc J j r)) := by
  let d := halfScale J r
  have hd : 0 < d := halfScale_pos J hr
  let A := fun y => Wc J j y * bessel (order J) (4*π*√(r*y)/J.D.q) / (√y:ℝ)
  let B := fun t => Wc J j ((d*t)^2) * bessel (order J) t
  have he (t : ℝ) (htt : 0 < t) : A ((d*t)^2) = B t / ((d*t:ℝ):ℂ) := by
    have hq : 0 < (J.D.q:ℝ) := by exact_mod_cast J.D.positive
    have hss : 4*π*(√r*(d*t))/J.D.q = t := by
      unfold d halfScale base
      field_simp
      ring
    unfold A B
    rw [Real.sqrt_mul hr.le,Real.sqrt_sq (mul_pos hd htt).le,hss]
  have hk : (2:ℂ)*d = ((J.D.q/(2*π*√r):ℝ):ℂ) := by
    rw [← Complex.ofReal_ofNat,← Complex.ofReal_mul]
    congr 1
    unfold d halfScale base
    ring
  exact (substitution hd A B he).trans
    (congrArg₂ (· * ·) hk (transformed J j hgs ht hr h H))

/-- **Formula (5.5) of the manuscript for the differentiated weight.**
The residue of the shift is the polynomial `B` of §21, and the sign of
the pole factor appears. -/
theorem bessel_complement (hgs : GaussianShift) (ht : 1 ≤ T J) {r : ℝ} (hr : 0 < r)
    (h : 4 < Sieve.K J) (H : DLMF) :
    (∫ y in Ioi (0:ℝ), DiffTrace.weighted J (T J) j 2 y *
        bessel (order J) (4*π*√(r*y)/J.D.q) / √y) =
      (-1:ℝ)^j * (J.D.q / (2*π*√r)) *
        (DiffTrace.B J (T J) j r - DiffTrace.weighted J (T J) j 2 r) := by
  have hc := complex_complement J j hgs ht hr (by linarith [twice_ell J]) H
  have hcast : (∫ y in Ioi (0:ℝ), Wc J j y * bessel (order J) (4*π*√(r*y)/J.D.q) / (√y:ℝ))
      = ((∫ y in Ioi (0:ℝ), DiffTrace.weighted J (T J) j 2 y *
          bessel (order J) (4*π*√(r*y)/J.D.q) / √y : ℝ):ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    rw [Complex.ofReal_div,Complex.ofReal_mul,← real_part J j hy,real_weight J j hy.le]
  rw [hcast] at hc
  have hre := congrArg Complex.re hc
  rw [Complex.ofReal_re] at hre
  rw [hre,show ((J.D.q/(2*π*√r):ℝ):ℂ) *
      ((-1:ℂ)^j * (iteratedDeriv j (F J r) 0 / (T J:ℂ)^j - Wc J j r))
      = (((-1:ℝ)^j * (J.D.q/(2*π*√r)) : ℝ):ℂ) *
        (iteratedDeriv j (F J r) 0 / (T J:ℂ)^j - Wc J j r) from by push_cast; ring,
    Complex.re_ofReal_mul,Complex.sub_re,shift_B J j hr,
    show (Wc J j r).re = Wr J j r from rfl,real_part J j hr]

/-- Absolute integrability of the `y` integrand of the differentiated
complement.  It needs no transform identity and no contour rule. -/
theorem absolute (ht : 1 ≤ T J) {r : ℝ} (hr : 0 < r) (h : 4 < Sieve.K J) :
    IntegrableOn (fun y : ℝ => DiffTrace.weighted J (T J) j 2 y *
      bessel (order J) (4*π*√(r*y)/J.D.q) / √y) (Ioi (0:ℝ)) := by
  let d := halfScale J r
  have hd : 0 < d := halfScale_pos J hr
  let A := fun y => Wr J j y * bessel (order J) (4*π*√(r*y)/J.D.q) / √y
  have hi := (product_integrable J j ht hd (by linarith [twice_ell J])).integral_prod_left
  have hu : IntegrableOn (fun t => Wr J j ((d*t)^2) * bessel (order J) t) (Ioi (0:ℝ)) := by
    apply hi.re.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t htt
    dsimp only [Function.uncurry]
    rw [at_scale J j hd htt]
    change (Wc J j ((d*t)^2) * (bessel (order J) t:ℂ)).re = _
    simp [Wr,Complex.mul_re]
  have he : IntegrableOn (fun t => (d*t)*A ((d*t)^2)) (Ioi (0:ℝ)) := by
    apply hu.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t htt
    have hq : 0 < (J.D.q:ℝ) := by exact_mod_cast J.D.positive
    have hss : 4*π*(√r*(d*t))/J.D.q = t := by
      unfold d halfScale base
      field_simp
      ring
    dsimp only [A]
    rw [Real.sqrt_mul hr.le,Real.sqrt_sq (mul_pos hd htt).le,hss,
      mul_div_cancel₀ _ (mul_pos hd htt).ne']
  have hp := (integrableOn_Ioi_comp_mul_left_iff (fun t => t*A (t^2)) 0 hd).mp he
  have hA : IntegrableOn A (Ioi (0:ℝ)) := by
    apply (integrableOn_Ioi_comp_rpow_iff' A (by norm_num : (2:ℝ) ≠ 0)).mp
    simpa [Real.rpow_two,show (2:ℝ)-1=1 by norm_num,smul_eq_mul] using hp
  apply hA.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  dsimp only [A]
  rw [real_part J j hy]

end QuadraticTwists.Arithmetic.RankComplement
