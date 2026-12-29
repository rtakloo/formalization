import HilbertHarmonic

/-! §§22, 28, 29. The same selected family and event are used at every R,
although the ambient support of the approximating tests can change. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Density
open Finset Filter Topology Moments
variable {ι : Type*} [DecidableEq ι]

/-- The deliberately explicit internal obligations at one finite set of places.
The weights on the selected family are d times the local Euler correction P. -/
structure LocalStage (s : ℕ → Finset ι) (d P : ℕ → ι → ℝ)
    (hit : ℕ → ι → Prop) (b u : ℝ) where
  ambient : ℕ → Finset ι
  contains : ∀ k, s k ⊆ ambient k
  weight : ℕ → ι → ℝ
  restrict : ∀ k, ∀ i ∈ s k, weight k i = d k i * P k i
  A : ℕ → ℕ → ι → ℝ
  control : Cutoff ambient weight (fun k i => if i ∈ s k then 1 else 0) A
  m : ℕ → ℝ
  B : ℕ → ℝ
  massLimit : Tendsto m atTop (𝓝 b)
  signLimit : Tendsto B atTop (𝓝 (2*b))
  mass : ∀ n, Tendsto (fun k => ∑ i ∈ ambient k, weight k i * A n k i)
    atTop (𝓝 (m n))
  estimates : ∀ θ : ℝ, 0 < θ → θ < u → ∀ n,
    Estimates ambient (fun k i => weight k i * A n k i) hit θ (B n)

variable {s : ℕ → Finset ι} {d : ℕ → ι → ℝ} {hit : ℕ → ι → Prop}
  [∀ k, DecidablePred (hit k)] {b u : ℝ}

omit [∀ k, DecidablePred (hit k)] in
theorem LocalStage.selected {P : ℕ → ι → ℝ} (G : LocalStage s d P hit b u)
    (k : ℕ) (Y : ι → ℝ) :
    ∑ i ∈ G.ambient k, G.weight k i * (if i ∈ s k then 1 else 0) * Y i =
    ∑ i ∈ s k, d k i * P k i * Y i := by
  have hf : (G.ambient k).filter (fun i => i ∈ s k) = s k := by
    ext i
    exact mem_filter.trans ⟨fun h => h.2, fun hi => ⟨G.contains k hi, hi⟩⟩
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, ← sum_filter, hf]
  exact sum_congr rfl fun i hi => by rw [G.restrict k i hi]

theorem LocalStage.pair {P : ℕ → ι → ℝ} (G : LocalStage s d P hit b u) (hu : 0 < u) :
    Tendsto (fun k => ∑ i ∈ s k, d k i * P k i) atTop (𝓝 b) ∧
    Lower (fun k => ∑ i ∈ (s k).filter (hit k), d k i * P k i) (b*u/(1+u)) := by
  obtain ⟨hm,he⟩ := harmonic_pair G.control hu G.massLimit G.signLimit G.mass G.estimates
  refine ⟨hm.congr (fun k => ?_), ?_⟩
  · simpa using G.selected k (fun _ => 1)
  intro p hp
  filter_upwards [he p hp] with k hk
  rw [G.selected k (fun i => if hit k i then 1 else 0)] at hk
  simpa only [mul_ite, mul_one, mul_zero, sum_filter] using hk

/-- Arbitrary limiting length. At u = 1/4 this gives 1/5, and at u = 1/3
it gives 1/4. This is a conditional reduction, not Theorem 22.1. -/
theorem count_from_stages {P : ℕ → ℕ → ι → ℝ} {a : ℕ → ℝ}
    (H : Comparison s d P a) (hb : 0 < b) (hu : 0 < u)
    (G : ∀ R, LocalStage s d (P R) hit b u) :
    Tendsto (fun k => a k * (s k).card) atTop (𝓝 b) ∧
    u/(1+u) ≤ liminf (fun k => (((s k).filter (hit k)).card : ℝ) / (s k).card) atTop := by
  let t := fun k => (s k).filter (hit k)
  have ht (k) : t k ⊆ s k := filter_subset _ _
  obtain ⟨e,he,hc⟩ := H.uniform
  have hm : Tendsto (fun k => a k * (s k).card) atTop (𝓝 b) :=
    limit_transfer he (fun R => ((G R).pair hu).1)
      (fun R => (hc R).mono fun k hk => hk _ (Subset.refl _))
  have hl : Lower (fun k => a k * (t k).card) (b*(u/(1+u))) := by
    rw [← mul_div_assoc]
    refine pass_lower (g := fun R k => ∑ i ∈ t k, d k i * P R k i)
      tendsto_const_nhds he (fun R => ((G R).pair hu).2) fun R => ?_
    filter_upwards [hc R] with k hk
    linarith only [(abs_le.mp (hk _ (ht k))).1]
  refine ⟨hm, ?_⟩
  have hup (k : ℕ) : ((t k).card : ℝ) / (s k).card ≤ 1 := by
    by_cases hz : (s k).card = 0
    · simp [hz]
    apply (div_le_iff₀ (by positivity : 0 < ((s k).card : ℝ))).mpr
    rw [one_mul]
    exact_mod_cast card_le_card (ht k)
  apply (le_liminf_iff (isBoundedUnder_of_eventually_le
    (Eventually.of_forall hup)).isCoboundedUnder_ge
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall
      (fun k => by positivity : ∀ k, 0 ≤ ((t k).card : ℝ) / (s k).card)))).mpr
  intro p hp
  filter_upwards [lower_ratio hl hm hb p hp] with k hk
  simpa only [mul_div_mul_left _ _ (H.pos k).ne'] using hk

end QuadraticTwists.Hilbert.Density
