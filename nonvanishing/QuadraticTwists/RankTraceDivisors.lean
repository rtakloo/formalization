import QuadraticTwists.RankTransform
import QuadraticTwists.RankZeroFrequency

/-!
# The differentiated trace over the divisor pairs

The §5 passage from the series of one divisor pair to the nonzero
frequencies and the zero term, repeated for the two differentiated
weights.  The only change is the sign of the two pole factors, which the
zero term carries as `(-1)^(j+l)`; for the two orders of `Rank.indices n`
that sign is one.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankTraceDivisors
open Real Finset Set MeasureTheory Poisson DoublePoisson
open Sieve TraceError Transform Arithmetic.Joint.LogTilt.RankProfile
variable {ι : Type} (S : Partition ι) (J : Instance) (j l : ℕ)

/-- The integral of the dual kernel of one divisor pair. -/
def integral (u v : ℕ) := ∫ x in Ioi (0:ℝ), RankKernel.G J j l u v x

/-- The series of the differentiated trace over the divisor pairs. -/
def total (r : ℕ) : ℂ := 4 * ∑ u ∈ r.divisors,
  (alpha J.D u : ℂ) * RankOffSeries.modTrace J j l (datum J) (datum J) u (r/u)

/-- The zero term of the differentiated trace. -/
def zero (r : ℕ) : ℝ := 4 * alpha J.D r *
  ∑ u ∈ r.divisors, cq J.D * ((-1:ℝ)^(j+l) * integral J j l u (r/u))

variable [Countable ι]

/-- **The zero frequency of one divisor pair, in the trace's own
normalization.** -/
theorem zero_term (hgs : DiffTrace.GaussianShift) (Hd : Arithmetic.Complement.DLMF)
    (hT : 1 ≤ T J) (hK : 4 < Sieve.K J) (hsgn : sign J.F J.D = (-1:ℂ)^j)
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    4 * (alpha J.D u : ℂ) * OffSeries.outer J * Arithmetic.Transform.coeff J v J.D.q *
        (RankKernel.I₀ J j l u v:ℂ) =
      ((4 * alpha J.D (u*v) * (cq J.D * ((-1:ℝ)^(j+l) * integral J j l u v)):ℝ):ℂ) := by
  letI : NeZero J.D.q := ⟨J.D.positive.ne'⟩
  letI : NeZero (datum J).q := ⟨J.D.positive.ne'⟩
  have hh : (-1:ℂ)^J.F.halfWeight * (datum J).χ (-1) = (-1:ℂ)^j := by
    rw [datum,Gauss.neg_one]
    exact hsgn
  have he := RankZeroFrequency.contribution hgs Hd J hT j l (datum J) rfl hh hu hv hK
  rw [← Nat.cast_mul,← Nat.cast_mul] at he
  rw [Arithmetic.Transform.coeff_pos,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul,
    Complex.ofReal_ofNat,OffSeries.char_eq J (datum J) (Gauss.nat_value _),
    OffSeries.char_eq J (datum J) (Gauss.nat_value _)]
  unfold OffSeries.outer integral
  simp only [← mul_div_assoc,← mul_assoc] at he ⊢
  exact he

/-- **One divisor pair.** -/
theorem one_divisor (hgs : DiffTrace.GaussianShift) (A : Formula)
    (Hd : Arithmetic.Complement.DLMF) (hT : 2 < T J) (hK : 4 ≤ Sieve.K J)
    (hK' : 4 < Sieve.K J) (hell : 2 ≤ MellinBounds.ell J)
    (hsgn : sign J.F J.D = (-1:ℂ)^j) {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    4 * ((alpha J.D u : ℂ) *
        RankOffSeries.modTrace J j l (datum J) (datum J) u v) =
      RankTransform.part S J j l u v +
        ((4 * alpha J.D (u*v) * (cq J.D * ((-1:ℝ)^(j+l) * integral J j l u v)):ℝ):ℂ) := by
  rw [← zero_term J j l hgs Hd (by linarith) hK' hsgn hu hv,
    RankTransform.part,RankTransform.waves,
    (RankTransform.unweighted S J j l hgs A hT hK hell hu hv).tsum_eq,
    RankOffSeries.modTrace]
  simp_rw [RankOffSeries.full,RankOffSeries.originalSum,tsum_mul_left]
  ring

/-- **All divisor pairs of the trace index.** -/
theorem all_divisors (hgs : DiffTrace.GaussianShift) (A : Formula)
    (Hd : Arithmetic.Complement.DLMF) (hT : 2 < T J) (hK : 4 ≤ Sieve.K J)
    (hK' : 4 < Sieve.K J) (hell : 2 ≤ MellinBounds.ell J)
    (hsgn : sign J.F J.D = (-1:ℂ)^j) (r : ℕ) :
    total J j l r = RankTransform.oscillation S J j l r + (zero J j l r : ℝ) := by
  rw [total,RankTransform.oscillation,zero]
  push_cast
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' := Nat.pos_of_mem_divisors hu
  have hv := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hu).2)
    (Nat.mem_divisors.mp hu).1) hu'
  have h1 := one_divisor S J j l hgs A Hd hT hK hK' hell hsgn hu' hv
  rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hu).1] at h1
  push_cast at h1
  linear_combination h1

end QuadraticTwists.Arithmetic.RankTraceDivisors
