import HilbertHarmonicOrdinaryQuarter

/-! §30, lines 7014–7019 (with §28, lines 6687–6710). The passage from
fixed tests to their uniform limit does not use that the limit is an
indicator. When the local tests converge uniformly to bounded weights
with product G on the packet, both parts of (harm) hold with the weight
G inserted: the weighted mass tends to the product of the local limits
and the weighted mass of the full-value event is eventually above every
number below one quarter of it. The spectral error is bounded by the
uniform error times the fixed conductor majorant. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Filter Topology QuadraticTwists.Moments QuadraticTwists.Hilbert.Density
open scoped Classical
variable {F ι : Type} [Field F] [NumberField F]
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

theorem harmonic_weighted_approximation {S : Set (Ideal (𝓞 F))} {K : ℕ → ℝ}
    {s : ℕ → Finset ι} (hs : ∀ p ∈ S, p ≠ ⊤) (hk : Tendsto K atTop atTop)
    (E : Finset (FinitePlace F)) (d : ℕ → ι → ℝ) (hd : ∀ k, ∀ i ∈ s k, 0 ≤ d k i)
    (J U : ℕ → ι → FinitePlace F → ℝ) (A : ℕ → ℕ → ι → FinitePlace F → ℝ)
    (δ : ℕ → ℝ) (he : ∀ n, 0 ≤ δ n) (ht : Tendsto δ atTop (𝓝 0))
    (localTests : ∀ n k, ∀ i ∈ s k, ∀ v ∈ E,
      (0 ≤ A n k i v ∧ A n k i v ≤ 1) ∧ |J k i v| ≤ 1 ∧
      (U k i v = 0 ∨ U k i v = 1) ∧
      (U k i v = 0 → A n k i v = 0 ∧ J k i v = 0) ∧ |A n k i v - J k i v| ≤ δ n)
    (b : FinitePlace F → ℝ) (m : ℕ → FinitePlace F → ℝ)
    (hm : ∀ v ∈ E, Tendsto (fun n => m n v) atTop (𝓝 (b v)))
    (hit : ℕ → ι → Prop) :
    let B := ∏ v ∈ E, b v
    let w := fun n k i => d k i * ∏ v ∈ E, A n k i v
    let major := fun k i => d k i * ∏ v ∈ E, U k i v
    (∃ B₀ D : ℝ, ∀ᶠ k in atTop, ∃ a : ι → Ideal (𝓞 F) → ℝ,
      (∀ i ∈ s k, a i 1 = 1) ∧ WW S (K k) B₀ D (s k) (major k) a) →
    (∀ n, ∃ D : ℝ, ∀ᶠ k in atTop, ∃ a : ι → Ideal (𝓞 F) → ℝ,
      (∀ i ∈ s k, a i 1 = 1) ∧ WW S (K k) (∏ v ∈ E, m n v) D (s k) (w n k) a) →
    Tendsto (fun k => ∑ i ∈ s k, d k i * ∏ v ∈ E, J k i v) atTop (𝓝 B) ∧
    ∀ (ε : ℝ) (σ : FinitePlace F → ℝ) (z : ℕ → FinitePlace F → ℝ),
    ε * (∏ v ∈ E, σ v) = 1 →
    (∀ v ∈ E, Tendsto (fun n => z n v) atTop (𝓝 (σ v * b v))) →
    let plus := fun n => (∏ v ∈ E, m n v) + ε * (∏ v ∈ E, z n v)
    (∀ θ : ℝ, 0 < θ → θ < 1/3 → ∀ n, ∃ x : ℕ → ι → ℝ,
      Tendsto (fun k => ∑ i ∈ s k, w n k i * x k i) atTop (𝓝 (plus n)) ∧
      Tendsto (fun k => ∑ i ∈ s k, w n k i * x k i ^ 2) atTop (𝓝 (2*plus n*(1+θ)/θ)) ∧
      Tendsto (fun k => ∑ i ∈ s k, w n k i * (if hit k i then 0 else |x k i|)) atTop (𝓝 0)) →
    Lower (fun k => ∑ i ∈ s k, d k i * (∏ v ∈ E, J k i v) *
      (if hit k i then 1 else 0)) (B/4) := by
  intro B w major hmajor hww
  obtain ⟨B₀,htr⟩ := hmajor
  have bound := (harmonic_ww_mass hs hk htr).eventually_lt_const (show B₀ < B₀+1 by linarith)
  have cut : Nonempty (Cutoff s d (fun k i => ∏ v ∈ E, J k i v)
      (fun n k i => ∏ v ∈ E, A n k i v)) := by
    refine ⟨⟨fun k i => ∏ v ∈ E, U k i v,fun n => (E.card:ℝ)*δ n,B₀+1,hd,?_,
      fun n => mul_nonneg (by positivity) (he n),?_,bound.mono (fun _ h => h.le)⟩⟩
    · intro n k i hi
      have h := localTests n k i hi
      exact harmonic_product_error E (A n k i) (J k i) (U k i)
        (fun v hv => by rw [abs_of_nonneg (h v hv).1.1]; exact (h v hv).1.2)
        (fun v hv => (h v hv).2.1) (fun v hv => (h v hv).2.2.1)
        (fun v hv => (h v hv).2.2.2.1) (fun v hv => (h v hv).2.2.2.2)
    · simpa only [mul_zero] using ht.const_mul (E.card:ℝ)
  have H := cut.some
  have lim : Tendsto (fun n => ∏ v ∈ E, m n v) atTop (𝓝 B) :=
    tendsto_finset_prod E hm
  constructor
  · exact H.mass lim (fun n => harmonic_ww_mass hs hk (hww n))
  intro ε σ z sign hz plus fixed
  have hp : Tendsto plus atTop (𝓝 (2*B)) := by
    have h := lim.add ((tendsto_finset_prod E hz).const_mul ε)
    rw [prod_mul_distrib,← mul_assoc,sign,one_mul] at h
    simpa only [plus,B,two_mul] using h
  have Hhit := H.event hit (by norm_num : (0:ℝ) < 1/3) hp (by
    intro θ hθ hu n
    obtain ⟨x,h1,h2,h0⟩ := fixed θ hθ hu n
    exact fixed_test s (w n) x hit hθ
      (fun k i hi => mul_nonneg (hd k i hi)
        (prod_nonneg fun v hv => (localTests n k i hi v hv).1.1)) h1 h2 h0)
  rw [show B*(1/3)/(1+1/3) = B/4 by ring] at Hhit
  exact Hhit

/-- Both parts of (harm) with a bounded nonnegative weight G on the
packet Ω. The hypotheses are those of the cutoff data of §28 except
that the product of the limiting local weights is G on Ω instead of
one. -/
theorem harmonic_weighted_full_cutoff (E : Finset (FinitePlace F)) (K h : ℕ → ℝ)
    (Ω : ℕ → Finset ι) (d : ℕ → ι → ℝ) (b : FinitePlace F → ℝ) (Z : ℕ → ι → ℂ)
    (hk : Tendsto K atTop atTop) (hh : Tendsto h atTop atTop)
    (G : ℕ → ι → ℝ) (hG : ∀ k, ∀ i ∈ Ω k, 0 ≤ G k i)
    (s : ℕ → Finset ι) (J U : ℕ → ι → FinitePlace F → ℝ)
    (A : ℕ → ℕ → ι → FinitePlace F → ℝ) (δ : ℕ → ℝ) (m z : ℕ → FinitePlace F → ℝ)
    (ε : ℝ) (σ : FinitePlace F → ℝ) (L : ℕ → ι → ℝ)
    (hd : ∀ k, ∀ i ∈ s k, 0 ≤ d k i) (sub : ∀ k, Ω k ⊆ s k)
    (sel : ∀ k, ∀ i ∈ s k, (∏ v ∈ E, J k i v) = if i ∈ Ω k then G k i else 0)
    (he : ∀ n, 0 ≤ δ n) (ht : Tendsto δ atTop (𝓝 0))
    (tests : ∀ n k, ∀ i ∈ s k, ∀ v ∈ E,
      (0 ≤ A n k i v ∧ A n k i v ≤ 1) ∧ |J k i v| ≤ 1 ∧
      (U k i v = 0 ∨ U k i v = 1) ∧
      (U k i v = 0 → A n k i v = 0 ∧ J k i v = 0) ∧ |A n k i v - J k i v| ≤ δ n)
    (hm : ∀ v ∈ E, Tendsto (fun n => m n v) atTop (𝓝 (b v)))
    (sign : ε * (∏ v ∈ E, σ v) = 1)
    (hz : ∀ v ∈ E, Tendsto (fun n => z n v) atTop (𝓝 (σ v * b v)))
    (law : ∀ᶠ k in atTop, ∀ i ∈ Ω k, d k i ≠ 0 → omittedEulerLaw E (L k i) (Z k i))
    (major : ∃ B₀ D : ℝ, ∀ᶠ k in atTop, ∃ a : ι → Ideal (𝓞 F) → ℝ,
      (∀ i ∈ s k, a i 1 = 1) ∧ WW (mixedPrimeSet E) (K k) B₀ D (s k)
        (fun i => d k i * ∏ v ∈ E, U k i v) a)
    (ww : ∀ n, ∃ D : ℝ, ∀ᶠ k in atTop, ∃ a : ι → Ideal (𝓞 F) → ℝ,
      (∀ i ∈ s k, a i 1 = 1) ∧ WW (mixedPrimeSet E) (K k) (∏ v ∈ E, m n v) D (s k)
        (fun i => d k i * ∏ v ∈ E, A n k i v) a)
    (fixed : ∀ θ : ℝ, 0 < θ → θ < 1/3 → ∀ n, ∃ x : ℕ → ι → ℝ,
      Tendsto (fun k => ∑ i ∈ s k, (d k i * ∏ v ∈ E, A n k i v) * x k i) atTop
        (𝓝 ((∏ v ∈ E, m n v) + ε * (∏ v ∈ E, z n v))) ∧
      Tendsto (fun k => ∑ i ∈ s k, (d k i * ∏ v ∈ E, A n k i v) * x k i ^ 2) atTop
        (𝓝 (2*((∏ v ∈ E, m n v) + ε * (∏ v ∈ E, z n v))*(1+θ)/θ)) ∧
      Tendsto (fun k => ∑ i ∈ s k, (d k i * ∏ v ∈ E, A n k i v) *
        (if centralThreshold (K k) (h k/2) < |L k i| then 0 else |x k i|)) atTop (𝓝 0)) :
    Tendsto (fun k => ∑ i ∈ Ω k, d k i * G k i) atTop (𝓝 (∏ v ∈ E, b v)) ∧
    Lower (fun k => ∑ i ∈ harmonicFullEvent K h Ω Z k, d k i * G k i)
      ((∏ v ∈ E, b v)/4) := by
  let hit := fun k i => centralThreshold (K k) (h k/2) < |L k i|
  obtain ⟨mass,event⟩ := harmonic_weighted_approximation
    (fun p hp => (adjoint_base_primes E p hp).2.ne_top) hk E d hd J U A
    δ he ht tests b m hm hit major ww
  have lower := event ε σ z sign hz fixed
  have eqsum (k : ℕ) (Y : ι → ℝ) :
      (∑ i ∈ s k, d k i * (∏ v ∈ E, J k i v) * Y i) = ∑ i ∈ Ω k, d k i * G k i * Y i := by
    rw [← sum_subset (sub k) (fun i hi hn => by rw [sel k i hi,if_neg hn]; ring)]
    exact sum_congr rfl fun i hi => by rw [sel k i (sub k hi),if_pos hi]
  constructor
  · have e : (fun k => ∑ i ∈ s k, d k i * ∏ v ∈ E, J k i v) =
        fun k => ∑ i ∈ Ω k, d k i * G k i := by
      funext k
      simpa only [mul_one] using eqsum k (fun _ => 1)
    rw [← e]
    exact mass
  have lower' : Lower (fun k => ∑ i ∈ Ω k, d k i * G k i *
      (if centralThreshold (K k) (h k/2) < |L k i| then 1 else 0)) ((∏ v ∈ E, b v)/4) := by
    intro t ht'
    filter_upwards [lower t ht'] with k hk'
    rwa [← eqsum k (fun i => if hit k i then 1 else 0)]
  have tr := full_event_transfer E hk hh Ω (fun k i => d k i * G k i) L Z
    (fun k i hi => mul_nonneg (hd k i (sub k hi)) (hG k i hi))
    (law.mono fun k hl i hi hne => hl i hi (left_ne_zero_of_mul hne)) lower'
  simpa only [harmonicFullEvent,mul_ite,mul_one,mul_zero,← sum_filter] using tr

end QuadraticTwists.Hilbert.Hecke
