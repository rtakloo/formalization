import QuadraticTwists.RankResidueModel

/-!
# The value of the §21.1 diagonal series

The three steps of the diagonal are now joined: the summand of the
diagonal is a vertical integral, the integral on the line of real part
two is the integral on a left line plus the residue at the origin, the
residue is the coefficient of the model, and the left line is small.
What comes out is the §21.1 analogue of `DiagonalMellin.uniform`: for a
single monomial of the second statistic the inner series of the diagonal
is the coefficient of the model, with an error that is an arbitrary power
of the quotient of the divisor by the weight.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankDiagonalValue
open Complex Finset MeasureTheory
open Arithmetic.RankDiagonalKernel Arithmetic.RankDiagonalLine Arithmetic.RankDiagonalSum
open Arithmetic.RankDiagonalLeft Arithmetic.RankResidueModel
open Arithmetic.RankNumeratorStrip Arithmetic.DiagonalMellin MellinBounds Sieve
open Arithmetic.Joint.LogTilt.RankProfile

/-- The residue of the model, the main term of the inner series of the
diagonal for the monomial of order `b` of the second statistic. -/
def value (J : Instance) (j b u : ℕ) : ℝ :=
  ((j.factorial:ℂ) * Exceptions.PairEuler.cQ J.D.q.primeFactors * (T J:ℂ) *
    DiffTrace.coeff (DiffTrace.numeratorD (K J) (T J) J.D.q j b *
      DiffTrace.twistExp (Real.log (u:ℝ)/T J)) (j+b+1)).re


/-- The constant of the mollifier in the two normalizations. -/
theorem cQ_eq_cq (D : Twist) :
    Exceptions.PairEuler.cQ D.q.primeFactors = ((TraceError.cq D : ℝ):ℂ) := by
  rw [← Arithmetic.DiagonalMellin.removed_zero D]
  unfold Arithmetic.DiagonalMellin.removed Exceptions.PairEuler.cQ
  exact Finset.prod_congr rfl fun p _ => by
    simp only [Arithmetic.DiagonalMellin.prime,sub_zero,Complex.cpow_neg_one,one_div]

/-- **The residue of the model is real.** Every coefficient in it is a
Taylor coefficient of a function real on a right interval. -/
theorem value_cast (J : Instance) (hK : 2 < K J) (hT : 1 ≤ T J) (j b u : ℕ) :
    ((value J j b u : ℝ):ℂ) = (j.factorial:ℂ) *
      Exceptions.PairEuler.cQ J.D.q.primeFactors * (T J:ℂ) *
      DiffTrace.coeff (DiffTrace.numeratorD (K J) (T J) J.D.q j b *
        DiffTrace.twistExp (Real.log (u:ℝ)/T J)) (j+b+1) := by
  have hT0 : (0:ℝ) < T J := by linarith
  have hreal : ∃ x : ℝ, (j.factorial:ℂ) *
      Exceptions.PairEuler.cQ J.D.q.primeFactors * (T J:ℂ) *
      DiffTrace.coeff (DiffTrace.numeratorD (K J) (T J) J.D.q j b *
        DiffTrace.twistExp (Real.log (u:ℝ)/T J)) (j+b+1) = (x:ℂ) := by
    refine ⟨(j.factorial:ℝ) * TraceError.cq J.D * T J *
      (∑ i ∈ Finset.range (j+b+2), DiffTrace.regular (T J) j b
        (DiffTrace.jet (DiffTrace.arch (K J) (J.D.q:ℝ) (T J)))
        (DiffTrace.jet (DiffTrace.stripped J.D.q (T J))) (j+b+1-i) *
          DiffTrace.ec (-1) i * (Real.log (u:ℝ)/T J)^i),?_⟩
    rw [DiffTrace.twist_series (DiffTrace.D_analytic hK hT _ _ _),cQ_eq_cq]
    push_cast
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [DiffTrace.D_coeff hK hT]
  obtain ⟨x,hx⟩ := hreal
  rw [value,hx,Complex.ofReal_re]

/-- **The inner series of the diagonal is the residue of the model**, up
to an arbitrary power of the quotient of the divisor by the weight.  The
constant depends on the two orders and on the chosen power only. -/
theorem diagonal_value (hps : DiffTrace.PolyShift) (H : RankZetaGrowth.ZetaGrowth)
    (j b m : ℕ) (hm : 0 < m) (hbm : b < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : Instance) (u : ℕ), 0 < u → 1 ≤ T J → 4*(m:ℝ) ≤ K J →
      Summable (dterm J j b u) ∧
      |(∑' i, dterm J j b u i) - value J j b u|
        ≤ C * T J * (J.D.q:ℝ)^b * ((u:ℝ)/K J)^m := by
  obtain ⟨C,hC,hbound⟩ := diagonal_left H j b m hm hbm
  refine ⟨C,hC,fun J u hu hT hK => ?_⟩
  have hm' : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hT0 : (0:ℝ) < T J := by linarith
  have hK2 : 2 < K J := by linarith
  have hell : 0 < MellinBounds.ell J + -(m:ℝ) := by
    rw [MellinBounds.twice_ell] at hK; linarith
  have hneg : T J * (-(m:ℝ)) - b < 0 := by nlinarith
  have hwide : -((m+b:ℕ):ℝ)*(T J) ≤ T J * (-(m:ℝ)) - b := by
    push_cast
    nlinarith
  have hsum := sum_line J j b u hT hu
  rw [diagonal_shift J hps H j b u hu (show (-(m:ℝ)) < 0 by linarith) hell
      (m := m+b) (by omega) hT hneg hwide,
    residue_model J hK2 hT j b hu,Complex.add_re] at hsum
  refine ⟨hsum.summable,?_⟩
  rw [hsum.tsum_eq,value,add_sub_cancel_right]
  exact le_trans (Complex.abs_re_le_norm _) (hbound J u hu hT hK)

end QuadraticTwists.Arithmetic.RankDiagonalValue
