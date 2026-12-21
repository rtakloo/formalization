import QuadraticTwists.RankDiagonalPairs
import QuadraticTwists.RankWeightData
import QuadraticTwists.RankMixedDiagonal

/-!
# The mixed trace split over its diagonal

`RankMixed.pair_split_coprime` splits the trace of a pair of
differentiated statistics into the diagonal, indexed by the divisor pairs
of the trace index and by the residues prime to the conductor, and an
off-diagonal double series.  `RankDiagonalPairs.diagonal_pairs` evaluates
the diagonal.  Here the two are put together: the trace is the diagonal
of the manuscript, less the integrals of the zero frequencies, which the
dual sum cancels, plus the off-diagonal series, up to the errors of the
inner evaluation.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankMixedSplit
open Finset Set MeasureTheory
open scoped Classical
open Arithmetic.RankDiagonalInner Arithmetic.RankDiagonalPairs Arithmetic.RankMixed
open Arithmetic.RankDiagonalWeight
open Sieve TraceError Arithmetic.RankFirst Arithmetic.Joint.LogTilt.RankProfile

/-- **The mixed trace, its diagonal and its off-diagonal.**  The sum of
the zero frequencies is carried: the dual sum of §21.1 cancels it, and it
is not an error. -/
theorem mixed_split (hps : DiffTrace.PolyShift) (H : RankZetaGrowth.ZetaGrowth)
    (hgs : DiffTrace.GaussianShift) (hem : Arithmetic.EulerZero.EulerMaclaurin)
    (Hh : SecondStart.Hecke) (j k N : ℕ) (hN : 2 ≤ N) (hkN : k < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : Instance) {η A M Cd : ℝ}
      (_ : Data J j (fun n => DiffTrace.weighted J (T J) j 2 n) η A M Cd)
      (_ : Data J k (fun n => DiffTrace.weighted J (T J) k 2 n) η A M Cd)
      (r : ℕ), 0 < r → 1 ≤ (r:ℝ) → (r:ℝ) ≤ K J → 1 ≤ T J → 4*((N+2:ℕ):ℝ) ≤ K J →
      |tracePair J (value J j) (value J k) r - mixedDiagonal J j k r
          + 4 * alpha J.D r * cq J.D *
            (∑ p ∈ r.divisorsAntidiagonal,
              ∫ x in Ioi (0:ℝ), RankKernel.G J j k (p.1:ℝ) (p.2:ℝ) x)
          - ∑' p : ℕ × ℕ, coeffV J (fun n => DiffTrace.weighted J (T J) j 2 n) p.1 *
              coeffV J (fun n => DiffTrace.weighted J (T J) k 2 n) p.2 *
              offWeight J r p.1 p.2|
        ≤ 4 * ∑ p ∈ r.divisorsAntidiagonal,
            (C * (∑ b ∈ range (k+1), |wcoeff J k b (Real.log (p.2:ℝ)/T J)| * (J.D.q:ℝ)^b) *
              T J * ((p.1:ℝ)/K J)^N + C * ((p.2:ℝ)/p.1) * ((p.2:ℝ)/K J)^N) := by
  obtain ⟨C,hC,h⟩ := diagonal_pairs hps H hgs hem j k N hN hkN
  refine ⟨C,hC,fun J η A M Cd H₁ H₂ r hr hr1 hrK hT hk => ?_⟩
  have hoff := off_summable H₁ H₂ hr1 hrK
  rw [pair_split_coprime Hh H₁ H₂ hr hoff]
  have hinner : ∀ p : ℕ × ℕ,
      (∑' b : ℕ, if Nat.Coprime b J.D.q then
        DiffTrace.weighted J (T J) j 2 ((b*p.1 : ℕ):ℝ) *
          DiffTrace.weighted J (T J) k 2 ((b*p.2 : ℕ):ℝ) / b else 0)
        = ∑' i, innerV J j k p.1 p.2 i :=
    fun p => tsum_congr fun i => inner_eq J j k p.1 p.2 i
  simp only [hinner]
  have hcancel : ∀ a b c d : ℝ, a + d - b + c - d = a - (b - c) := by intro a b c d; ring
  rw [hcancel]
  exact h J r hr hT hk

end QuadraticTwists.Arithmetic.RankMixedSplit
