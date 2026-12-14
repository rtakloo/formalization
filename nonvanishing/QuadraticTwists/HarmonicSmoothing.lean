import QuadraticTwists.SharpDensity

/-! # Transferring the two smoothing obligations from harmonic probability

The comparison constant may depend on the fixed truncation. It is chosen
before the taper, the weight and the event. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open Instance TraceError Real Finset Filter Topology Moments
variable (J : ℕ → Instance)

theorem clip_domination (H : SecondStart.Hecke) (D : Transfer.Ramanujan)
    (T : Transfer.Inputs (fun k => (J k).F)) {N : ℕ} (hN : 0 < N) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ k in atTop, ∀ i,
      (Transfer.tilted (J k).F N (T.pos k)).w i ≤
        B * (Transfer.tilted (J k).F 1 (T.pos k)).w i := by
  obtain ⟨C,hC,hc⟩ := Transfer.observable_bound H D N
  refine ⟨4*C,by positivity,?_⟩
  have hm : Tendsto (fun k => Transfer.total (J k).F 1) atTop (𝓝 1) := by
    simpa only [Transfer.total,Transfer.raw_one] using Transfer.harmonic_mass T
  filter_upwards [hm.eventually_lt_const (show (1:ℝ) < 2 by norm_num),
    Transfer.total_adequate T hN] with k hk ht
  intro i
  let μ := Transfer.tilted (J k).F 1 (T.pos k)
  let ν := Transfer.tilted (J k).F N (T.pos k)
  have hu : weight (J k).F i ≤ 2 * μ.w i := by
    rw [← Transfer.raw_one,← Transfer.scaled _ _ (T.pos k)]
    exact mul_le_mul_of_nonneg_right hk.le (μ.nonneg i)
  have hv : max (Transfer.observable (J k).F N i) 0 ≤ C :=
    max_le ((le_abs_self _).trans (hc _ _)) hC.le
  change ν.w i ≤ 4*C * μ.w i
  calc
    _ ≤ 2 * (Transfer.total (J k).F N * ν.w i) := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (ν.nonneg i) (by linarith)
    _ = 2 * (weight (J k).F i * max (Transfer.observable (J k).F N i) 0) := by
      rw [Transfer.scaled,Transfer.raw]
    _ ≤ 2 * (2 * μ.w i * C) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hu hv (le_max_right _ _) (by
        exact mul_nonneg (by norm_num) (μ.nonneg _))) (by norm_num)
    _ = _ := by ring

theorem smoothing_of_domination (μ ν : Weights J) (P : Finset ℕ) {a B : ℝ} {b : ℕ → ℝ}
    (hb : 0 < B) (h : ∀ᶠ k in atTop, ∀ i, (ν k).w i ≤ B * (μ k).w i)
    (H : Smoothing J μ P a b) : Smoothing J ν P a b := by
  obtain ⟨⟨e,he,hc⟩,ht⟩ := H
  constructor
  · refine ⟨fun j => B * e j,by simpa using he.const_mul B,?_⟩
    intro j
    filter_upwards [h,hc j] with k hk hkc
    apply le_trans _ (mul_le_mul_of_nonneg_left hkc hb.le)
    unfold Family.second Family.mean
    rw [Finset.mul_sum]
    exact sum_le_sum fun i _ => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hk i) (sq_nonneg _)
  · intro j
    obtain ⟨t,ht',hm⟩ := ht j
    refine ⟨t,ht',?_⟩
    have hh := hm.const_mul B
    rw [mul_zero] at hh
    apply squeeze_zero' (Eventually.of_forall fun k => Family.mass_nonneg _ _ k) _ hh
    filter_upwards [h] with k hk
    unfold Family.mass Family.mean
    rw [Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    simp only [family,exceptional,Set.mem_setOf_eq]
    split
    · simpa using hk i
    · simp

/-- Conditional form of the exact size threshold in Theorem 1.4.
Only harmonic smoothing at the indicated fixed prime sets is used. -/
theorem density_of_harmonic_smoothing {δ M ε : ℝ}
    (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (T : Transfer.Inputs (fun k => (J k).F)) (D : Transfer.Ramanujan)
    (hd : 0 ≤ δ) (hd' : δ < 1/2) (hm : 0 < M) (he : 0 < ε)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
    (smooth : ∀ N : ℕ, 0 < N → ∀ a : ℝ, 0 < a → a < (1-2*δ)/3 →
      Smoothing J (fun k => Transfer.tilted (J k).F 1 (T.pos k)) (Transfer.places N) a
        (fun k => log (K (J k)) ^ (-(1/2:ℝ)-ε))) :
    Moments.Lower (fun k =>
      let s := Transfer.thresholdSet (J k) (log (K (J k)) ^ (-(1/2:ℝ)-ε))
      min ((s.card:ℝ)/(J k).F.d) (∑ i ∈ s, weight (J k).F i)) ((1-2*δ)/(4+δ)) := by
  refine density_of_smoothing J E H F T D hd hd' hm he hw hs hq ?_
  intro N hN a ha ha'
  obtain ⟨B,hB,h⟩ := clip_domination J H.hecke D T hN
  exact smoothing_of_domination J _ _ _ hB h (smooth N hN a ha ha')

end QuadraticTwists.Arithmetic.Sieve
