import QuadraticTwists.ResonatorRows

/-! # Theorem 20.5 on the arithmetic family
The exponent range is open. The proof uses Soundararajan's squarefree
resonator and the Heap–Li comparison as in the manuscript. A finite
geometric mesh of agreement primes replaces the asymptotic prime
sums, and an exponential tilt replaces the variance argument.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Large
open Real Filter Topology Finset Sieve TraceError Resonance

theorem exponential_sequence (H : FirstMoment.External) (A : DoublePoisson.Formula)
    (hh : SecondStart.Hecke) (F : Active.Fourier) (hcub : Cubic) (hw : Weight)
    (hs : Siegel) (ho : OrderedAtOne) (hm : MertensAP)
    (P : Pair) (R : ℕ → Pair) (h₁ : ∀ k, (R k).D₁ = P.D₁) (h₂ : ∀ k, (R k).D₂ = P.D₂)
    (hk : Tendsto (fun k => K (left (R k))) atTop atTop)
    {c ε : ℝ} (hc : 0 < c) (hc' : c < 1/√2) (he : 0 < ε) :
    ∀ᶠ k in atTop, (K (left (R k)))^(1-ε) ≤
      ((hits (R k) (threshold (R k) c) (threshold (R k) c)).card : ℝ) := by
  obtain ⟨d,hd,hD⟩ := lower hs ho zero_lt_one
  obtain ⟨k,hk'⟩ := (hk.eventually
    (eventually_ge_atTop ((P.D₁.q:ℝ) * P.D₂.q))).exists
  have hl : Lproduct (R k) = Lproduct P := congrArg (limUnder atTop)
    (show partialL (R k) = partialL P by funext n; rw [partialL,partialL,h₁,h₂])
  have hk0 := zero_lt_one.trans (weight_gt (left (R k)))
  have hL : 0 < Lproduct P := lt_of_lt_of_le (by positivity)
    ((hD (R k) (by rw [h₁,h₂]; exact hk')).trans_eq hl)
  obtain ⟨a,δ,ha,ha',hδ,_,hgap⟩ := parameters hc hc'
  have h₀ : c < √(2*a) := hgap.trans_le (mul_le_of_le_one_left (by positivity) (by linarith))
  obtain ⟨b,hb,hb'⟩ := exists_between h₀
  have hb0 := hc.trans hb
  have hbsq : b^2/(2*a) < 1 := by
    rw [div_lt_one (by positivity)]
    exact (Real.lt_sqrt hb0.le).mp hb'
  obtain ⟨β,hβ,hβ'⟩ := exists_between hbsq
  have hβ0 : 0 < β := lt_trans (by positivity) hβ
  have hθ : b^2/(2*β)/a < 1 := by
    rw [div_lt_one ha,div_lt_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ (show 0 < 2*a by positivity)).mp hβ]
  obtain ⟨θ,hθ,hθ'⟩ := exists_between hθ
  have hθ0 : 0 < θ := lt_trans (by positivity) hθ
  obtain ⟨M,_,hM⟩ := window_lower P hm hβ0 hβ'
  exact count_from_primes H A hh F hcub hw P R h₁ h₂ hk hL ha ha' hθ0 hθ' hc hb
    (prime_rows P R h₁ h₂ hk ha hb0 hβ0 ((div_lt_iff₀ ha).mp hθ) hM) he

/-- Fixed compatible twists, uniformly over all sufficiently large
admissible single weights and all choices of normalized basis. -/
theorem theorem20_5 (H : FirstMoment.External) (A : DoublePoisson.Formula)
    (hh : SecondStart.Hecke) (F : Active.Fourier) (hcub : Cubic) (hw : Weight)
    (hs : Siegel) (ho : OrderedAtOne) (hm : MertensAP)
    (P : Pair) {c ε : ℝ} (hc : 0 < c) (hc' : c < 1/√2) (he : 0 < ε) :
    ∃ N : ℝ, ∀ R : Pair, N ≤ K (left R) → R.D₁ = P.D₁ → R.D₂ = P.D₂ →
      K (left R)^(1-ε) ≤ ((hits R (threshold R c) (threshold R c)).card : ℝ) := by
  by_contra! h
  choose R hK h₁ h₂ hf using fun k : ℕ => h (k:ℝ)
  have hk : Tendsto (fun k => K (left (R k))) atTop atTop :=
    tendsto_atTop_mono hK tendsto_natCast_atTop_atTop
  obtain ⟨k,hk'⟩ := (exponential_sequence H A hh F hcub hw hs ho hm P R h₁ h₂ hk hc hc' he).exists
  exact not_lt_of_ge hk' (hf k)

end QuadraticTwists.Arithmetic.Large
