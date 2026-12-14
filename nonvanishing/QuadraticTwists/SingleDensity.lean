import QuadraticTwists.TiltMoment
import QuadraticTwists.TypicalLimit
import QuadraticTwists.TaperCost
import QuadraticTwists.HarmonicSmoothing

/-! # The single-twist size threshold, Theorem 1.4

Both measures use the same subset. The two estimates for the smoothing
argument are proved for harmonic probability before changing measure.
There is no smooth-moment or exceptional-set premise. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open Real Finset Filter Topology TraceError Instance
open scoped ContDiff

variable (J : ℕ → Instance) {a δ M ε : ℝ}

/-- Lemma 10.1 in the unnormalized harmonic convention, for arbitrary
real smooth compactly supported cutoffs vanishing on [1,∞). -/
theorem lemma_10_1 (P : Finset ℕ) (E : PrimeEstimates) (H : Petersson.Inputs)
    (hh : SecondStart.Hecke) (D : Transfer.Ramanujan) (hp : ∀ p ∈ P, Nat.Prime p)
    (hω : ∀ k i, 0 < weight (J k).F i) (ha : 0 < a) (ha' : a < 1/3) (he : 0 < ε)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (w : ℝ → ℝ) (hd : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (hs : ∀ t : ℝ, 1 ≤ t → w t = 0) :
    Tendsto (fun k => ∑ i ∈ univ.filter
      (fun i => log (K (J k))^((3/2:ℝ)+ε) < |rawTaperOf (box (J k) P a) w i|),
        weight (J k).F i) atTop (𝓝 0) := by
  have hprob := typical_raw_for J P H D hp hω he hw
    (Typical.estimates J P E H hh ha ha' hw) w hd hc hs
  have ht : Tendsto (fun k => Transfer.total (J k).F 1) atTop (𝓝 1) := by
    simpa only [Transfer.total,Transfer.raw_one,Transfer.index_zero,mean,mul_one,if_pos rfl] using
      Transfer.fixed_gram J H hw 0 0
  have hl := ht.mul hprob
  rw [mul_zero] at hl
  refine hl.congr' (Eventually.of_forall fun k => ?_)
  rw [Law.mass,Finset.mul_sum]
  exact sum_congr rfl fun i _ => by rw [Transfer.scaled,Transfer.raw_one]

theorem harmonic_smoothing (P : Finset ℕ) (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (D : Transfer.Ramanujan) (hp : ∀ p ∈ P, Nat.Prime p)
    (hω : ∀ k i, 0 < weight (J k).F i) (hd : 0 ≤ δ) (hm : 0 < M)
    (ha : 0 < a) (ha' : a < (1-2*δ)/3) (he : 0 < ε)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) :
    Smoothing J (fun k => Transfer.tilted (J k).F 1 (hω k)) P a
      (fun k => log (K (J k)) ^ (-(1/2:ℝ)-ε)) :=
  ⟨taper_cost J P E H F hp hd hm ha ha' hw hs hq hω,
    typical_limit J P E H.first.petersson D hp hω ha hd hm he hw hq
      (Typical.taper_estimates J P E H.first.petersson H.hecke ha (by linarith) hw)⟩

/-- Theorem 1.4 at the stated threshold. -/
theorem density (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (T : Transfer.Inputs (fun k => (J k).F)) (D : Transfer.Ramanujan)
    (hd : 0 ≤ δ) (hd' : δ < 1/2) (hm : 0 < M) (he : 0 < ε)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) :
    Moments.Lower (fun k =>
      let s := Transfer.thresholdSet (J k) (log (K (J k)) ^ (-(1/2:ℝ)-ε))
      min ((s.card:ℝ)/(J k).F.d) (∑ i ∈ s, weight (J k).F i)) ((1-2*δ)/(4+δ)) :=
  density_of_harmonic_smoothing J E H F T D hd hd' hm he hw hs hq
    (fun N _ _ ha ha' => harmonic_smoothing J (Transfer.places N) E H F D
      (Transfer.places_prime N) T.pos hd hm ha ha' he hw hs hq)

/-- Specialization with the outside weight comparison given by its
two explicit formulas. Petersson supplies the Gram limit. -/
theorem density_from_formulas (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (D : Transfer.Ramanujan)
    (hω : ∀ k i, 0 < weight (J k).F i)
    {L : ∀ k, Fin (J k).F.d → ℝ} {A : ℤ → ℝ}
    (heich : Transfer.EichlerSelberg (fun k => (J k).F) A)
    (hsym : Transfer.SymmetricSquare (fun k => (J k).F) L)
    (hd : 0 ≤ δ) (hd' : δ < 1/2) (hm : 0 < M) (he : 0 < ε)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) :
    Moments.Lower (fun k =>
      let s := Transfer.thresholdSet (J k) (log (K (J k)) ^ (-(1/2:ℝ)-ε))
      min ((s.card:ℝ)/(J k).F.d) (∑ i ∈ s, weight (J k).F i)) ((1-2*δ)/(4+δ)) :=
  density J E H F (Transfer.from_formulas J H.first.petersson hw hω heich hsym)
    D hd hd' hm he hw hs hq

/-- The same quarter holds for subpower conductors, along any compatible
sequence, at the threshold of Theorem 1.4. -/
theorem quarter (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (T : Transfer.Inputs (fun k => (J k).F)) (D : Transfer.Ramanujan)
    (he : 0 < ε)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : Tendsto (fun k => log ((J k).D.q:ℝ) / log (K (J k))) atTop (𝓝 0)) :
    Moments.Lower (fun k =>
      let s := Transfer.thresholdSet (J k) (log (K (J k)) ^ (-(1/2:ℝ)-ε))
      min ((s.card:ℝ)/(J k).F.d) (∑ i ∈ s, weight (J k).F i)) (1/4) := by
  have ht : Tendsto (fun x : ℝ => (1-2*x)/(4+x)) (𝓝[>] 0) (𝓝 (1/4)) := by
    have hc : ContinuousAt (fun x : ℝ => (1-2*x)/(4+x)) 0 := by fun_prop (disch := norm_num)
    simpa [ContinuousWithinAt] using hc.continuousWithinAt (s := Set.Ioi 0)
  apply Moments.lower_of_limit ht
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))] with x hx hx'
  change 0 < x at hx
  refine density J E H F T D hx.le hx' zero_lt_one he hw hs ?_
  filter_upwards [hq.eventually_lt_const hx] with k hk
  have hj := Real.log_pos (weight_gt (J k))
  have hp := zero_lt_one.trans (weight_gt (J k))
  have hd : (0:ℝ) < (J k).D.q := Nat.cast_pos.mpr (J k).D.positive
  rw [one_mul,← Real.log_le_log_iff hd (by positivity),Real.log_rpow hp]
  exact ((div_lt_iff₀ hj).mp hk).le

end QuadraticTwists.Arithmetic.Sieve
