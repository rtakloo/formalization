import QuadraticTwists.RankDiagonalWeight
import QuadraticTwists.SimpleZeroDivisors

/-!
# The diagonal of the mixed trace over the divisor pairs

`RankDiagonalWeight.inner_weight` evaluates the inner series of one
divisor pair.  Summing over the `τ(r)` pairs of `r` and restoring the
twist character gives the diagonal of the mixed trace of §21.1 in the
form that `SimpleZeroDivisors.mixedDiagonal` uses, less the integrals of
the zero frequencies, which the dual sum cancels.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankDiagonalPairs
open Finset Set MeasureTheory
open scoped Classical
open Arithmetic.RankDiagonalInner Arithmetic.RankDiagonalWeight Sieve TraceError
open Arithmetic.Joint.LogTilt.RankProfile

/-- **The summand of the manuscript's inner series is the summand of the
diagonal series.**  Units of the conductor are the residues prime to it,
and the two products are the same. -/
theorem inner_eq (J : Instance) (j k u v : ℕ) (i : ℕ) :
    (if Nat.Coprime i J.D.q then
        DiffTrace.weighted J (T J) j 2 ((i*u : ℕ):ℝ) *
          DiffTrace.weighted J (T J) k 2 ((i*v : ℕ):ℝ) / i else 0)
      = innerV J j k u v i := by
  haveI : NeZero J.D.q := ⟨J.D.positive.ne'⟩
  rw [innerV,RankKernel.V,RankKernel.V,Nat.mul_comm u i,Nat.mul_comm v i]
  by_cases hc : Nat.Coprime i J.D.q
  · rw [if_pos hc,if_pos ((ZMod.isUnit_iff_coprime i J.D.q).mpr hc)]
  · rw [if_neg hc,if_neg (fun h => hc ((ZMod.isUnit_iff_coprime i J.D.q).mp h))]

/-- Regrouping of the three finite sums of the diagonal. -/
theorem regroup (s : Finset (ℕ×ℕ)) (a c t : ℝ) (X E I : ℕ×ℕ → ℝ) :
    a * (∑ p ∈ s, X p) - (a * (c * t * ∑ p ∈ s, E p) - a * c * ∑ p ∈ s, I p)
      = a * ∑ p ∈ s, (X p - (c * t * E p - c * I p)) := by
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- **The diagonal of the mixed trace.**  The sum of the inner series
over the divisor pairs of `r`, with the twist character restored, is
`mixedDiagonal` less the integrals of the zero frequencies. -/
theorem diagonal_pairs (hps : DiffTrace.PolyShift) (H : RankZetaGrowth.ZetaGrowth)
    (hs : DiffTrace.GaussianShift) (hem : Arithmetic.EulerZero.EulerMaclaurin)
    (j k N : ℕ) (hN : 2 ≤ N) (hkN : k < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : Instance) (r : ℕ), 0 < r → 1 ≤ T J →
      4*((N+2:ℕ):ℝ) ≤ K J →
      |4 * alpha J.D r * (∑ p ∈ r.divisorsAntidiagonal, ∑' i, innerV J j k p.1 p.2 i)
          - (mixedDiagonal J j k r - 4 * alpha J.D r * cq J.D *
              ∑ p ∈ r.divisorsAntidiagonal,
                ∫ x in Ioi (0:ℝ), RankKernel.G J j k (p.1:ℝ) (p.2:ℝ) x)|
        ≤ 4 * ∑ p ∈ r.divisorsAntidiagonal,
            (C * (∑ b ∈ range (k+1), |wcoeff J k b (Real.log (p.2:ℝ)/T J)| * (J.D.q:ℝ)^b) *
              T J * ((p.1:ℝ)/K J)^N + C * ((p.2:ℝ)/p.1) * ((p.2:ℝ)/K J)^N) := by
  obtain ⟨C,hC,h⟩ := inner_weight hps H hs hem j k N hN hkN
  refine ⟨C,hC,fun J r hr hT hk => ?_⟩
  have hpair : ∀ p ∈ r.divisorsAntidiagonal, 0 < p.1 ∧ 0 < p.2 := by
    intro p hp
    obtain ⟨he,hr0⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    constructor
    · rcases Nat.eq_zero_or_pos p.1 with h0|h0
      · exact absurd (by rw [← he,h0,zero_mul]) hr0
      · exact h0
    · rcases Nat.eq_zero_or_pos p.2 with h0|h0
      · exact absurd (by rw [← he,h0,mul_zero]) hr0
      · exact h0
  have hdiag : mixedDiagonal J j k r = 4 * alpha J.D r * (cq J.D * T J *
      ∑ p ∈ r.divisorsAntidiagonal,
        DiffTrace.eval j k (DiffTrace.actual (K J) (T J) J.D.q j k) DiffTrace.power
          (Real.log (p.1:ℝ)/T J) (Real.log (p.2:ℝ)/T J)) := by
    rw [mixedDiagonal,actAt]
    simp only [coordLog]
    ring
  rw [hdiag,regroup,abs_mul]
  refine mul_le_mul ?_ ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_))
    (abs_nonneg _) (by norm_num)
  · calc |4 * alpha J.D r| = 4 * |alpha J.D r| := by
          rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
      _ ≤ 4 * 1 := mul_le_mul_of_nonneg_left (FirstMoment.character J.D r) (by norm_num)
      _ = 4 := by norm_num
  · obtain ⟨h1,h2⟩ := hpair p hp
    exact (h J p.1 p.2 h1 h2 hT hk).2

end QuadraticTwists.Arithmetic.RankDiagonalPairs
