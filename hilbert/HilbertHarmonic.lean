import HilbertSmall

/-! §28. Combine both exceptional-set estimates, the fixed-test moments,
and the approximation of local indicators. Only product weight growth
is implicit in the choice of sequence. No individual weight enters. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Density
open Finset Filter Topology Moments
variable {ι : Type*} [DecidableEq ι]

/-- The two normalized observables are S/(r√R₀) and M₀F_J/((log K)^(3/2) R₀^5).
Their simultaneous failure means that at least one exceeds one in modulus. -/
def exceptional (s : Finset ι) (p q : ι → ℝ) :=
  s.filter fun i => 1 < |p i| ∨ 1 < |q i|

theorem markov_pair (s : Finset ι) (w p q : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∑ i ∈ s, w i * (if i ∈ exceptional s p q then 1 else 0) ≤
    (∑ i ∈ s, w i * p i^2) + ∑ i ∈ s, w i * q i^2 := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  split
  next h =>
    rcases (mem_filter.mp h).2 with hp | hq
    · have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hp.le 2
      rw [sq_abs] at h
      nlinarith [sq_nonneg (q i)]
    · have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hq.le 2
      rw [sq_abs] at h
      nlinarith [sq_nonneg (p i)]
  next => positivity

variable {s : ℕ → Finset ι} {w x p q : ℕ → ι → ℝ}

theorem exceptional_vanish (hw : ∀ k, ∀ i ∈ s k, 0 ≤ w k i)
    (hp : Tendsto (fun k => ∑ i ∈ s k, w k i * p k i^2) atTop (𝓝 0))
    (hq : Tendsto (fun k => ∑ i ∈ s k, w k i * q k i^2) atTop (𝓝 0)) :
    Tendsto (fun k => ∑ i ∈ s k, w k i *
      (if i ∈ exceptional (s k) (p k) (q k) then 1 else 0)) atTop (𝓝 0) := by
  have h := hp.add hq
  rw [zero_add] at h
  exact squeeze_zero (fun k => sum_nonneg fun i hi =>
    mul_nonneg (hw k i hi) (by split <;> norm_num))
    (fun k => markov_pair _ _ _ _ (hw k)) h

/-- Explicit analytic obligations at fixed test and fixed θ. The threshold
event must be the same for every θ and test used in the final limit. -/
structure Estimates (s : ℕ → Finset ι) (w : ℕ → ι → ℝ)
    (hit : ℕ → ι → Prop) (θ B : ℝ) where
  x : ℕ → ι → ℝ
  nonneg : ∀ k, ∀ i ∈ s k, 0 ≤ w k i
  first : Tendsto (fun k => ∑ i ∈ s k, w k i*x k i) atTop (𝓝 B)
  second : Tendsto (fun k => ∑ i ∈ s k, w k i*x k i^2) atTop (𝓝 (2*B*(1+θ)/θ))
  smooth : ∀ η : ℝ, 0 < η → ∃ y p q : ℕ → ι → ℝ,
    (∀ᶠ k in atTop, ∑ i ∈ s k, w k i * (x k i-y k i)^2 ≤ η^2) ∧
    Tendsto (fun k => ∑ i ∈ s k, w k i * p k i^2) atTop (𝓝 0) ∧
    Tendsto (fun k => ∑ i ∈ s k, w k i * q k i^2) atTop (𝓝 0) ∧
    (∀ᶠ k in atTop, ∀ i ∈ s k, ¬hit k i → |p k i| ≤ 1 → |q k i| ≤ 1 → |y k i| ≤ η)

variable {hit : ℕ → ι → Prop} [∀ k, DecidablePred (hit k)]

theorem Estimates.bound {θ B m : ℝ} (E : Estimates s w hit θ B) (ht : 0 < θ)
    (hm : Tendsto (fun k => ∑ i ∈ s k, w k i) atTop (𝓝 m)) :
    Lower (fun k => ∑ i ∈ s k, w k i*(if hit k i then 1 else 0)) (B/2*θ/(1+θ)) := by
  have hc := (hm.const_mul 2).add E.second
  let l := 2*m + 2*B*(1+θ)/θ
  have hl : l < |l| + 1 := by linarith [le_abs_self l]
  suffices h : Nonempty (Typical s w E.x hit) by
    exact h.some.density ht E.nonneg E.first E.second
  refine ⟨⟨|l|+1, by positivity, ?_, ?_⟩⟩
  · filter_upwards [hc.eventually_lt_const hl] with k hk
    simpa only [mul_add, sum_add_distrib, ← mul_sum, mul_comm _ (2:ℝ)] using hk.le
  intro η hη
  obtain ⟨y,p,q,hd,hp,hq,hg⟩ := E.smooth η hη
  refine ⟨y, fun k => exceptional (s k) (p k) (q k), hd,
    exceptional_vanish E.nonneg hp hq, ?_⟩
  filter_upwards [hg] with k hk
  intro i hi hmiss hgood
  apply hk i hi hmiss
  · exact le_of_not_gt fun h => hgood (mem_filter.mpr ⟨hi, Or.inl h⟩)
  · exact le_of_not_gt fun h => hgood (mem_filter.mpr ⟨hi, Or.inr h⟩)

/-- Conditional harmonic mass and event bounds (28.8) with general length
limit u. No uniform rate across the local tests is needed. -/
theorem harmonic_pair {d I : ℕ → ι → ℝ} {A : ℕ → ℕ → ι → ℝ}
    (H : Cutoff s d I A) {b u : ℝ} (hu : 0 < u)
    {m B : ℕ → ℝ} (hm : Tendsto m atTop (𝓝 b)) (hb : Tendsto B atTop (𝓝 (2*b)))
    (mass : ∀ n, Tendsto (fun k => ∑ i ∈ s k, d k i * A n k i) atTop (𝓝 (m n)))
    (E : ∀ θ : ℝ, 0 < θ → θ < u → ∀ n,
      Estimates s (fun k i => d k i * A n k i) hit θ (B n)) :
    Tendsto (fun k => ∑ i ∈ s k, d k i * I k i) atTop (𝓝 b) ∧
    Lower (fun k => ∑ i ∈ s k, d k i * I k i * (if hit k i then 1 else 0))
      (b*u/(1+u)) :=
  ⟨H.mass hm mass, H.event hit hu hb fun θ ht htu n =>
    (E θ ht htu n).bound ht (mass n)⟩

end QuadraticTwists.Hilbert.Density
