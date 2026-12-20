import QuadraticTwists.RankDiagonalGrowth

/-!
# The diagonal numerator across the strip

The contour move asks of the numerator two things: that it be analytic
across the strip, and that it grow polynomially there.  Both are
assembled here from the factors, the Laurent tower entering through the
growth of the stripped zeta function and the analyticity of its lift.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankNumeratorStrip
open Complex Set
open QuadraticTwists.Arithmetic.RankStripGrowth
open QuadraticTwists.Arithmetic.RankDiagonalGrowth
open QuadraticTwists.Arithmetic.RankDiagonalKernel
open Arithmetic.Joint.LogTilt.RankProfile
open Arithmetic.RankDiagonalLine Arithmetic.DiagonalMellin MellinBounds

variable (J : Instance)

/-- **The numerator is analytic** wherever the Gamma factor is regular. -/
theorem dnumerator_diff (b u : ℕ) {z : ℂ} (h : 0 < MellinBounds.ell J + z.re) :
    DifferentiableAt ℂ (dnumerator J b u) z := by
  have h1 : DifferentiableAt ℂ (MellinBounds.factor J 1) z :=
    MellinBounds.factor_diff J one_pos z h
  have h2 : DifferentiableAt ℂ
      (fun w : ℂ => Complex.exp (-w * ((Real.log (u:ℝ)):ℂ))) z :=
    ((differentiableAt_id.neg.mul_const _)).cexp
  have hent : Differentiable ℂ (DiffTrace.lift (DiffTrace.stripped J.D.q (T J)) b) :=
    fun w => (DiffTrace.lift_analytic
      ((DiffTrace.stripped_diff J.D.q (T J)).analyticAt w) b).differentiableAt
  have h3 : DifferentiableAt ℂ
      (fun w : ℂ => DiffTrace.lift (DiffTrace.stripped J.D.q (T J)) b ((T J:ℂ)*w)) z :=
    (hent ((T J:ℂ)*z)).comp z (differentiableAt_id.const_mul _)
  unfold dnumerator
  exact (h1.mul h2).mul (h3.mul_const _)

/-- **The numerator grows polynomially across the strip.** -/
theorem dnumerator_growth (H : RankZetaGrowth.ZetaGrowth) (b u : ℕ) (hu : 0 < u)
    {a : ℝ} (ha : a ≤ 2) (hell : 0 < MellinBounds.ell J + a)
    {m : ℕ} (hm : 0 < m) (hT : 1 ≤ T J)
    (hneg : T J * a - b < 0) (hwide : -(m:ℝ)*(T J) ≤ T J * a - b) :
    growthOn a 2 (dnumerator J b u) := by
  have hT0 : 0 < T J := by linarith
  have hstr : growthOn (T J * a - b) (T J * 2 + b)
      (DiffTrace.stripped J.D.q (T J)) :=
    stripped_growth H J.D.q J.D.positive hT hm hneg hwide
  have hlift : growthOn (T J * a) (T J * 2)
      (DiffTrace.lift (DiffTrace.stripped J.D.q (T J)) b) :=
    lift_growth (DiffTrace.stripped_diff J.D.q (T J)) b (T J * a) (T J * 2) hstr
  have hscale : growthOn a 2
      (fun z => DiffTrace.lift (DiffTrace.stripped J.D.q (T J)) b ((T J:ℂ)*z)) :=
    growth_scale hT0 hlift
  have hprod := growth_mul (growth_mul (factor_growth J ha hell) (exp_growth (s := a)
    (t := 2) hu)) (growth_mul hscale (growth_const
      (Exceptions.PairEuler.cQ J.D.q.primeFactors * (T J:ℂ))))
  exact hprod

/-- **The contour move for the diagonal.**  The integral on the line of
real part two is the integral on a line to the left of the origin plus
the residue, which is the Taylor sum of the numerator at the origin
against the coefficients of the kernel. -/
theorem diagonal_shift (hps : DiffTrace.PolyShift) (H : RankZetaGrowth.ZetaGrowth)
    (j b u : ℕ) (hu : 0 < u) {a : ℝ} (ha : a < 0)
    (hell : 0 < MellinBounds.ell J + a) {m : ℕ} (hm : 0 < m) (hT : 1 ≤ T J)
    (hneg : T J * a - b < 0) (hwide : -(m:ℝ)*(T J) ≤ T J * a - b) :
    (∫ t : ℝ, kernelAt J j u t * ((1/(T J:ℂ))^b *
        LSeries (LSeries.logMul^[b] (unitCoeff J.D.q)) (1 + line 2 t)))
      = DiffTrace.gaussianLine (j+b+1) (truncated (T J) j b) a (dnumerator J b u)
        + ∑ n ∈ Finset.range ((j+b+1)/2+1),
            DiffTrace.gaussianCoeff (truncated (T J) j b) n *
              (iteratedDeriv (j+b+1-2*n) (dnumerator J b u) 0 /
                ((j+b+1-2*n).factorial:ℂ)) := by
  have ha2 : a ≤ 2 := by linarith
  have hdiff : ∀ z : ℂ, z.re ∈ uIcc 2 a → DifferentiableAt ℂ (dnumerator J b u) z := by
    intro z hz
    rw [uIcc_of_ge ha2] at hz
    exact dnumerator_diff J b u (by linarith [hz.1])
  have hgro : DiffTrace.stripGrowth a (dnumerator J b u) :=
    stripGrowth_of ha2 (dnumerator_growth J H b u hu ha2 hell hm hT hneg hwide)
  have h := hps a (dnumerator J b u) (j+b+1) (truncated (T J) j b) ha.ne hdiff hgro
  rw [if_pos ha] at h
  rw [line_eq J (by linarith) j b u]
  linear_combination h

end QuadraticTwists.Arithmetic.RankNumeratorStrip
