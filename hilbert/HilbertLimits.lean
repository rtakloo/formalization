import HilbertDensity

/-! Sections 28–29. The parameter n indexes fixed local approximants.
Their errors need only be controlled eventually for each n separately. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Density
open Filter Topology Moments Finset

theorem pass_lower {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ} {c e : ℕ → ℝ} {b : ℝ}
    (hc : Tendsto c atTop (𝓝 b)) (he : Tendsto e atTop (𝓝 0))
    (hg : ∀ n, Lower (g n) (c n))
    (hle : ∀ n, ∀ᶠ k in atTop, g n k - e n ≤ f k) : Lower f b := by
  intro p hp
  obtain ⟨n, hn⟩ := ((hc.sub he).eventually_const_lt (show p < b-0 by simpa)).exists
  filter_upwards [hg n (p+e n) (lt_sub_iff_add_lt.mp hn), hle n] with k hk hl
  exact (lt_sub_iff_add_lt.mpr hk).trans_le hl

/-- The exact indicator mass is obtained by approximating on both sides. -/
theorem pass_mass {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ} {c e : ℕ → ℝ} {b : ℝ}
    (hc : Tendsto c atTop (𝓝 b)) (he : Tendsto e atTop (𝓝 0))
    (hg : ∀ n, Tendsto (g n) atTop (𝓝 (c n)))
    (herr : ∀ n, ∀ᶠ k in atTop, |g n k - f k| ≤ e n) :
    Tendsto f atTop (𝓝 b) := by
  apply tendsto_order.mpr
  constructor
  · exact pass_lower hc he (fun n _ h => (hg n).eventually_const_lt h)
      (fun n => (herr n).mono fun k hk => by linarith [(abs_le.mp hk).2])
  · intro p hp
    obtain ⟨n, hn⟩ := ((hc.add he).eventually_lt_const (show b+0 < p by simpa)).exists
    filter_upwards [(hg n).eventually_lt_const (show c n < p-e n by
      change c n + e n < p at hn
      linarith), herr n] with k hk hl
    linarith [(abs_le.mp hl).1]

/-- Approach the length exponent strictly from below. -/
theorem endpoint {f : ℕ → ℝ} {u b : ℝ} (hu : 0 < u)
    (h : ∀ θ : ℝ, 0 < θ → θ < u → Lower f (b*θ/(1+θ))) :
    Lower f (b*u/(1+u)) := by
  intro p hp
  have hc : ContinuousAt (fun t : ℝ => b*t/(1+t)) u :=
    (continuousAt_const.mul continuousAt_id).div (continuousAt_const.add continuousAt_id)
      (by change 1+u ≠ 0; positivity)
  have hl : ∀ᶠ t in 𝓝[<] u, p < b*t/(1+t) :=
    (hc.continuousWithinAt (s := Set.Iio u)).eventually_const_lt hp
  have ht : ∀ᶠ t in 𝓝[<] u, 0 < t :=
    (lt_mem_nhds hu).filter_mono nhdsWithin_le_nhds
  obtain ⟨θ,hθ,hpθ,huθ⟩ := (ht.and (hl.and self_mem_nhdsWithin)).exists
  exact h θ hθ huθ p hpθ

/-- B n represents B₊ and tends to twice the selected local mass.
The comparison of events is made for fixed n, before n tends to infinity. -/
theorem harmonic {f : ℕ → ℝ} {g : ℝ → ℕ → ℕ → ℝ} {B e : ℕ → ℝ} {u b : ℝ}
    (hu : 0 < u) (hb : Tendsto B atTop (𝓝 (2*b))) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ θ : ℝ, 0 < θ → θ < u → ∀ n, Lower (g θ n) (B n/2*θ/(1+θ)))
    (herr : ∀ θ : ℝ, 0 < θ → θ < u → ∀ n, ∀ᶠ k in atTop, g θ n k - e n ≤ f k) :
    Lower f (b*u/(1+u)) := by
  apply endpoint hu
  intro θ hθ hθu
  have hc := (((hb.div_const 2).mul_const θ).div_const (1+θ))
  rw [show 2*b/2 = b by ring] at hc
  exact pass_lower hc he (h θ hθ hθu) (herr θ hθ hθu)

/-- Conditional ordinary-count reduction. R enlarges the removed set of places.
The event t is independent of R. The comparison data and analytic estimates
are internal obligations, not assumed literature theorems. -/
theorem ordinary_quarter {ι : Type*} [DecidableEq ι] {s t : ℕ → Finset ι}
    {d : ℕ → ι → ℝ} {P : ℕ → ℕ → ι → ℝ} {a : ℕ → ℝ} {b : ℝ}
    (H : Comparison s d P a) (ht : ∀ k, t k ⊆ s k) (hb : 0 < b)
    (mass : ∀ R, Tendsto (fun k => ∑ i ∈ s k, d k i * P R k i) atTop (𝓝 b))
    (B e : ℕ → ℕ → ℝ) (g : ℕ → ℝ → ℕ → ℕ → ℝ)
    (hB : ∀ R, Tendsto (B R) atTop (𝓝 (2*b)))
    (he : ∀ R, Tendsto (e R) atTop (𝓝 0))
    (hl : ∀ R, ∀ θ : ℝ, 0 < θ → θ < 1/3 → ∀ n,
      Lower (g R θ n) (B R n/2*θ/(1+θ)))
    (herr : ∀ R, ∀ θ : ℝ, 0 < θ → θ < 1/3 → ∀ n, ∀ᶠ k in atTop,
      g R θ n k - e R n ≤ ∑ i ∈ t k, d k i * P R k i) :
    Tendsto (fun k => a k * (s k).card) atTop (𝓝 b) ∧
    1/4 ≤ liminf (fun k => ((t k).card : ℝ) / (s k).card) atTop := by
  apply H.quarter t ht hb mass
  intro R
  rw [show b/4 = b*(1/3)/(1+1/3) by ring]
  exact harmonic (by norm_num) (hB R) (he R) (hl R) (herr R)

end QuadraticTwists.Hilbert.Density
