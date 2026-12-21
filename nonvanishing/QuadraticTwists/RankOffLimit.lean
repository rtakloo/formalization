import QuadraticTwists.RankTraceDivisors
import QuadraticTwists.RankSecondStart
import QuadraticTwists.RankDiagonalWeight

/-!
# The off-diagonal window of §21.1 exhausts its lattice series

The §5 reordering of `OffSeries`, for the two differentiated weights.
The rectangular truncation `u*m < N`, `n < N` exhausts the pairs of
indices, and the triple series converges absolutely, so the window of the
off-diagonal tends to the lattice series over the moduli.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankOffLimit
open Finset Filter Topology Real Sieve Functional TraceError
open SecondStart (Hecke support)
open Arithmetic.RankOffSeries Arithmetic.RankDiagonalWeight Arithmetic.Joint.LogTilt.RankProfile

variable (J : Instance) (j l : ℕ)

/-- **The lattice series reorders into the Petersson errors.** -/
theorem reordered (hgs : DiffTrace.GaussianShift) (hT : 1 ≤ T J) (hK : 4 ≤ Sieve.K J)
    (hell : 2 ≤ MellinBounds.ell J) (hp : Petersson.Inputs) (D E : Poisson.Primitive)
    (hχ : ∀ n : ℕ, D.χ n = J.D.value n) (hψ : ∀ n : ℕ, E.χ n = J.D.value n)
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    HasSum (tracePiece J j l u v) (modTrace J j l D E u v) := by
  have hs : Summable (full J j l D E u v) :=
    (absolute hgs J j l hT hK hell D E hu hv).mul_left (OffSeries.outer J)
  have ht : ∑' p : (ℕ × ℕ) × ℕ, full J j l D E u v p.swap = modTrace J j l D E u v := by
    rw [modTrace, ← show (∑' p, full J j l D E u v p)
      = ∑' k : ℕ, ∑' p : ℕ × ℕ, full J j l D E u v (k,p) from hs.tsum_prod]
    exact (Equiv.prodComm (ℕ × ℕ) ℕ).tsum_eq (full J j l D E u v)
  rw [← ht]
  apply hs.prod_symm.hasSum.prod_fiberwise
  intro p
  rw [← per_indices hgs J j l hT hK hell hp D E hχ hψ hu hv p]
  exact (hs.prod_symm.prod_factor p).hasSum

/-- **The window of one divisor pair.** -/
theorem box_limit (hgs : DiffTrace.GaussianShift) (hT : 1 ≤ T J) (hK : 4 ≤ Sieve.K J)
    (hell : 2 ≤ MellinBounds.ell J) (hp : Petersson.Inputs) (D E : Poisson.Primitive)
    (hχ : ∀ n : ℕ, D.χ n = J.D.value n) (hψ : ∀ n : ℕ, E.χ n = J.D.value n)
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    Tendsto (fun N : ℕ => ∑ m ∈ support u N, ∑ n ∈ range N, tracePiece J j l u v (m,n))
      atTop (𝓝 (modTrace J j l D E u v)) := by
  have hs := reordered J j l hgs hT hK hell hp D E hχ hψ hu hv
  unfold HasSum at hs
  simpa only [Function.comp_def,sum_product] using hs.comp (OffSeries.rectangle u)

/-- **The off-diagonal window exhausts the lattice series over the
moduli.**  The §21.1 analogue of `OffSeries.limit`. -/
theorem limit (hgs : DiffTrace.GaussianShift) (hT : 1 ≤ T J) (hK : 4 ≤ Sieve.K J)
    (hell : 2 ≤ MellinBounds.ell J) (hp : Petersson.Inputs) (r : ℕ) :
    Tendsto (fun N => ((RankSecondStart.offSum J j l r N : ℝ) : ℂ)) atTop
      (𝓝 (RankTraceDivisors.total J j l r)) := by
  have h (u : ℕ) (hu : u ∈ r.divisors) : 0 < r/u :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hu).2)
      (Nat.mem_divisors.mp hu).1) (Nat.pos_of_mem_divisors hu)
  have hs := tendsto_finset_sum r.divisors (fun u hu =>
    (box_limit J j l hgs hT hK hell hp (Transform.datum J) (Transform.datum J)
      (Gauss.nat_value _) (Gauss.nat_value _)
      (Nat.pos_of_mem_divisors hu) (h u hu)).const_mul (alpha J.D u : ℂ))
  simpa only [RankTraceDivisors.total,RankSecondStart.offSum,tracePiece,Complex.ofReal_mul,
    Complex.ofReal_sum,Complex.ofReal_ofNat] using hs.const_mul 4

/-- **The diagonal window exhausts the inner series.**  The §21.1
analogue of `Diagonal.diagonal_limit`; the summability of the inner
series is the one `RankDiagonalWeight.inner_weight` provides. -/
theorem diagonal_limit (r : ℕ)
    (hsum : ∀ u ∈ r.divisors, Summable (innerV J j l u (r/u))) :
    Tendsto (RankSecondStart.diag J j l r) atTop
      (𝓝 (4 * alpha J.D r * ∑ u ∈ r.divisors, ∑' i, innerV J j l u (r/u) i)) := by
  unfold RankSecondStart.diag
  apply Tendsto.const_mul
  apply tendsto_finset_sum
  intro u hu
  have he : Tendsto (fun N => ∑ i ∈ Diagonal.window u (r/u) N, innerV J j l u (r/u) i)
      atTop (𝓝 (∑' i, innerV J j l u (r/u) i)) :=
    (show Tendsto _ _ _ from (hsum u hu).hasSum).comp (Diagonal.exhaustive _ _)
  refine he.congr fun N => ?_
  rw [Diagonal.window,sum_filter]
  exact sum_congr rfl fun m _ => by simp [innerV,ite_and]

/-- **The pair trace splits exactly.**  The §21.1 analogue of
`Transform.exact_split` before the Poisson transformation: the trace of
the two differentiated values is its diagonal inner series plus the
lattice series over the moduli. -/
theorem exact_split {η A M C : ℝ} {V W : ℕ → ℝ} (hgs : DiffTrace.GaussianShift)
    (H : Hecke) (hT : 1 ≤ T J) (hK : 4 ≤ Sieve.K J) (hell : 2 ≤ MellinBounds.ell J)
    (hp : Petersson.Inputs) (H₁ : RankFirst.Data J j V η A M C)
    (H₂ : RankFirst.Data J l W η A M C)
    (hV : ∀ n : ℕ, V n = RankKernel.V J j n) (hW : ∀ n : ℕ, W n = RankKernel.V J l n)
    (r : ℕ) (hr : 0 < r) (hsum : ∀ u ∈ r.divisors, Summable (innerV J j l u (r/u))) :
    (tracePair J (RankFirst.value J j) (RankFirst.value J l) r : ℂ) =
      ((4 * alpha J.D r * ∑ u ∈ r.divisors, ∑' i, innerV J j l u (r/u) i : ℝ) : ℂ)
        + RankTraceDivisors.total J j l r := by
  have hb := (RankSecondStart.window J j l H H₁ H₂ hV hW r hr).ofReal
  have hd := (diagonal_limit J j l r hsum).ofReal
  have ho := limit J j l hgs hT hK hell hp r
  refine tendsto_nhds_unique ?_ (hd.add ho)
  refine hb.congr fun N => ?_
  rw [RankSecondStart.split_trace,Complex.ofReal_add]

/-- **The trace, its diagonal and the nonzero frequencies.**  Combining
the exact split with `RankTraceDivisors.all_divisors`: the pair trace is
its diagonal inner series, the zero term of the dual sum and the
oscillation over the nonzero frequencies. -/
theorem trace_split {ι : Type} [Countable ι] (S : DoublePoisson.Partition ι)
    {η A M C : ℝ} {V W : ℕ → ℝ} (hgs : DiffTrace.GaussianShift)
    (H : Hecke) (A' : DoublePoisson.Formula) (Hd : Arithmetic.Complement.DLMF)
    (hT : 2 < T J) (hK : 4 ≤ Sieve.K J) (hK' : 4 < Sieve.K J)
    (hell : 2 ≤ MellinBounds.ell J) (hp : Petersson.Inputs)
    (hsgn : sign J.F J.D = (-1:ℂ)^j)
    (H₁ : RankFirst.Data J j V η A M C) (H₂ : RankFirst.Data J l W η A M C)
    (hV : ∀ n : ℕ, V n = RankKernel.V J j n) (hW : ∀ n : ℕ, W n = RankKernel.V J l n)
    (r : ℕ) (hr : 0 < r) (hsum : ∀ u ∈ r.divisors, Summable (innerV J j l u (r/u))) :
    (tracePair J (RankFirst.value J j) (RankFirst.value J l) r : ℂ) =
      ((4 * alpha J.D r * ∑ u ∈ r.divisors, ∑' i, innerV J j l u (r/u) i
        + RankTraceDivisors.zero J j l r : ℝ) : ℂ)
        + RankTransform.oscillation S J j l r := by
  rw [exact_split J j l hgs H (by linarith) hK hell hp H₁ H₂ hV hW r hr hsum,
    RankTraceDivisors.all_divisors S J j l hgs A' Hd hT hK hK' hell hsgn r]
  push_cast
  ring

end QuadraticTwists.Arithmetic.RankOffLimit
