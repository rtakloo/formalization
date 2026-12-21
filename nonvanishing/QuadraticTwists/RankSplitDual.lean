import QuadraticTwists.RankEntry
import QuadraticTwists.RankOffLimit
import QuadraticTwists.SimpleZeroDivisors

/-! # The differentiated dual trace, split for the summation, §21.1

`RankOffLimit.trace_split` already writes the trace of the two
differentiated values as its diagonal inner series, the zero frequency
of the dual sum and the oscillation over the nonzero frequencies.  What
is added here is the normalization of §7: dividing by the Hecke index
and reading each divisor pair as one entry, the error to be estimated
becomes a diagonal term, the residual of the stationary model, and the
stationary model itself.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankHyperbola
open Real Finset Sieve TraceError Transform Hyperbola Aggregate Poisson DoublePoisson
open Arithmetic.RankDiagonalWeight (innerV)
open Arithmetic.Joint.LogTilt.RankProfile

variable (J : Instance) (j l : ℕ)

/-- The error of §21.1 at one Hecke index: the pair trace against the
two differentiated values, less its diagonal model. -/
def pairError (r : ℕ) : ℝ :=
  tracePair J (RankFirst.value J j) (RankFirst.value J l) r - mixedDiagonal J j l r

/-- Everything the dual sum contributes at the zero frequency, less the
diagonal model, normalized by the Hecke index. -/
def diagonal (r : ℕ) : ℝ :=
  (4 * alpha J.D r * ∑ u ∈ r.divisors, ∑' i, innerV J j l u (r/u) i
    + RankTraceDivisors.zero J j l r - mixedDiagonal J j l r) / √(r:ℝ)

/-- One divisor pair of the oscillation is one normalized entry. -/
theorem as_entry (u v : ℕ) :
    (RankTransform.part Dyadic.partition J j l u v).re / √((u*v:ℕ):ℝ) =
      entry J (raw J j l) u v := by
  unfold RankTransform.part entry SaddleSum.entry Hyperbola.phase raw
  rw [OffSeries.char_eq J (datum J) (Gauss.nat_value J.D) u,datum,Gauss.nat_value]
  rw [← mul_div_assoc]
  rfl

/-- **The differentiated error at one index, split over its divisors.** -/
theorem split_index {η A M C : ℝ} {V W : ℕ → ℝ}
    (hgs : DiffTrace.GaussianShift) (H : SecondStart.Hecke)
    (A' : DoublePoisson.Formula) (Hd : Arithmetic.Complement.DLMF)
    (hT : 2 < T J) (hK : 4 ≤ Sieve.K J) (hK' : 4 < Sieve.K J)
    (hell : 2 ≤ MellinBounds.ell J) (hp : Petersson.Inputs)
    (hsgn : sign J.F J.D = (-1:ℂ)^j)
    (H₁ : RankFirst.Data J j V η A M C) (H₂ : RankFirst.Data J l W η A M C)
    (hV : ∀ n : ℕ, V n = RankKernel.V J j n) (hW : ∀ n : ℕ, W n = RankKernel.V J l n)
    (r : ℕ) (hr : 0 < r) (hsum : ∀ u ∈ r.divisors, Summable (innerV J j l u (r/u))) :
    pairError J j l r / √(r:ℝ) =
      diagonal J j l r + ∑ u ∈ r.divisors, entry J (raw J j l) u (r/u) := by
  have ht := congrArg Complex.re (RankOffLimit.trace_split J j l Dyadic.partition hgs H A' Hd hT hK hK' hell hp hsgn H₁ H₂ hV hW r hr hsum)
  simp only [RankTransform.oscillation,Complex.add_re,Complex.ofReal_re,
    Complex.re_sum] at ht
  have hs : ∑ u ∈ r.divisors, entry J (raw J j l) u (r/u)
      = ∑ u ∈ r.divisors,
        (RankTransform.part Dyadic.partition J j l u (r/u)).re / √(r:ℝ) := by
    refine (sum_congr rfl ?_).symm
    intro u hu
    simpa only [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hu)] using
      as_entry J j l u (r/u)
  rw [hs, ← Finset.sum_div, pairError, ht, diagonal, div_add_div_same]
  congr 1
  ring

/-- **The differentiated dual sum, split for the arithmetic
summation.** -/
theorem split_dual {η A M C : ℝ} {V W : ℕ → ℝ}
    (hgs : DiffTrace.GaussianShift) (H : SecondStart.Hecke)
    (A' : DoublePoisson.Formula) (Hd : Arithmetic.Complement.DLMF)
    (hT : 2 < T J) (hK : 4 ≤ Sieve.K J) (hK' : 4 < Sieve.K J)
    (hell : 2 ≤ MellinBounds.ell J) (hp : Petersson.Inputs)
    (hsgn : sign J.F J.D = (-1:ℂ)^j)
    (H₁ : RankFirst.Data J j V η A M C) (H₂ : RankFirst.Data J l W η A M C)
    (hV : ∀ n : ℕ, V n = RankKernel.V J j n) (hW : ∀ n : ℕ, W n = RankKernel.V J l n)
    (hsum : ∀ r : ℕ, ∀ u ∈ r.divisors, Summable (innerV J j l u (r/u)))
    {R : ℝ} (hR : 0 ≤ R) (β : ℕ → ℝ) :
    dual R β (pairError J j l) =
      test R β (diagonal J j l) + pairSum R β (residual J j l)
        + pairSum R β (entry J (model J j l)) := by
  have he (r : ℕ) (hr : r ∈ indices R) :
      β r * pairError J j l r / √(r:ℝ) = β r * diagonal J j l r +
      ∑ u ∈ r.divisors, β (u*(r/u)) * entry J (raw J j l) u (r/u) := by
    rw [mul_div_assoc, split_index J j l hgs H A' Hd hT hK hK' hell hp
      hsgn H₁ H₂ hV hW r (mem_Icc.mp hr).1 (hsum r), mul_add, Finset.mul_sum]
    refine congrArg (_ + ·) (sum_congr rfl ?_)
    intro u hu
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hu)]
  rw [dual,sum_congr rfl he,sum_add_distrib,
    reindex hR (fun u v => β (u*v) * entry J (raw J j l) u v),add_assoc]
  unfold Aggregate.test pairSum
  simp_rw [entry_split,mul_add,Finset.sum_add_distrib]

end QuadraticTwists.Arithmetic.RankHyperbola
