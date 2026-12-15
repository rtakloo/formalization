import QuadraticTwists.VarySquareTrace
import QuadraticTwists.SmallProductError

/-! # Moving mixed trace with arbitrary short prime insertions in §20.3.
The range argument adapts SmallProductError and WalkTrace.applied_mixed. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.VarySquare
open Finset Real Filter Topology Sieve TraceError Aggregate PrimeMoment ShortGaussian
open Sieve.MixedTransport WalkTrace Sieve.SmallProduct

variable (U : ℕ → Pair) (T : ℕ → Finset ℕ) (x y : ℕ → ℕ → ℝ) (i j : ℕ)
  {θ L t : ℝ}

theorem inserted_mixed (H : MixedReduction.External) (F : Active.Fourier)
    (hw : Tendsto (fun k => K (first (U k))) atTop atTop)
    (hi : Tendsto (fun k => log ((U k).D₁.q:ℝ) / log (K (first (U k)))) atTop (𝓝 0))
    (hj : Tendsto (fun k => log ((U k).D₂.q:ℝ) / log (K (first (U k)))) atTop (𝓝 0))
    (hT : ∀ k, T k ⊆ primes (Y (K (first (U k))))) (hb : RowBound x y)
    (ha : 0 < θ) (ht : 0 < t) (hat : θ+t < 1/3) (hl : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop,
      weighted (Cost.radius L θ (K (first (U k))))
        (insertPair (T k) (x k) (y k) i j (mixedError (U k))) ≤
          C * K (first (U k))^(-(1/3:ℝ) + θ + 3*t) := by
  let δ := min (t/20) ((1/3-θ-t)/2)
  have hd : 0 < δ := lt_min (by positivity) (by linarith)
  have hdt : δ ≤ t/20 := min_le_left _ _
  have ha' : θ+t < (1-2*δ)/3 := by
    linarith [show δ ≤ (1/3-θ-t)/2 from min_le_right _ _]
  have hl' := zero_lt_one.trans_le hl
  obtain ⟨W,K₀,hW,he⟩ := uniform_trace ht H F
  refine ⟨4^(i+j)*W*√L + 1,by positivity,?_⟩
  filter_upwards [hw.eventually (eventually_ge_atTop K₀),
    hw.eventually (Cost.ranges zero_lt_one hl hd.le (by positivity) ha'),
    LinearGaussian.short_lengths (fun k => first (U k)) hw ht (i+j),
    period_bound U hi hj hd,hb] with k hk hr hy hq hb'
  have hh := weight_gt (first (U k))
  have hpos := zero_lt_one.trans hh
  have hq' := period_ge (U k)
  have hp (n : ℕ) : TraceError.period (U k)^n ≤ K (first (U k))^(δ*(n:ℝ)) := by
    rw [Real.rpow_mul_natCast hpos.le]
    exact pow_le_pow_left₀ (zero_le_one.trans hq') hq n
  have h2 : TraceError.period (U k)^2 ≤ K (first (U k))^(1/12:ℝ) :=
    (hp 2).trans (Real.rpow_le_rpow_of_exponent_le hh.le (by push_cast; linarith))
  have h5 : TraceError.period (U k)^5 ≤ K (first (U k))^(t/4) :=
    (hp 5).trans (Real.rpow_le_rpow_of_exponent_le hh.le (by push_cast; linarith))
  obtain ⟨hr₁,_,_,_,hr₃⟩ := hr _ hq' (by rw [one_mul]; exact hq)
  have hv := he (U k) hk h2 h5 _ hr₁ hr₃
  have hY := zero_lt_one.trans_le hy.1
  have hc := radius_le i j (θ := θ) hh.le hl ht hy.2.2.1
  have hwt := (weighted_mono (mixedError (U k)) hc).trans hv
  have hr' : 0 ≤ Cost.radius L θ (K (first (U k))) := by unfold Cost.radius; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
  refine (pair_weight _ hr' hy.1 (hT k) (a := x k) (b := y k)
    (fun p _ => (hb' p).1) (fun p _ => (hb' p).2) i j).trans ?_
  rw [mul_pow]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hy.2.2.1 (by positivity : 0 ≤ (4:ℝ)^(i+j)))
    hwt (sum_nonneg fun _ _ => by positivity) (by positivity)).trans_eq
  rw [Cost.radius,Real.sqrt_mul hl'.le,sqrt_sq (by positivity)]
  have hpow : K (first (U k))^(-(1/3:ℝ) + θ + 3*t) =
      K (first (U k))^t * K (first (U k))^(-(1/3:ℝ)+t) * K (first (U k))^(θ+t) := by
    rw [← rpow_add hpos,← rpow_add hpos]
    ring_nf
  rw [hpow,show TraceError.left (U k) = first (U k) from rfl]
  ring

end QuadraticTwists.Arithmetic.Joint.VarySquare
