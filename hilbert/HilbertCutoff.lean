import HilbertLimits

/-! §28. A single conductor cutoff controls all events, including events that
depend on the weight. The ambient family must include the support of every
approximant. There is no uniformity assumption on the trace error in n. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Density
open Finset Filter Topology Moments
variable {ι : Type*}

/-- Error on a test bounded by one, with no sign condition on the test. -/
theorem cutoff_bound (s : Finset ι) (d A I U Y : ι → ℝ) {δ : ℝ}
    (hd : ∀ i ∈ s, 0 ≤ d i) (hy : ∀ i ∈ s, |Y i| ≤ 1)
    (ha : ∀ i ∈ s, |A i - I i| ≤ δ * U i) :
    |(∑ i ∈ s, d i * A i * Y i) - ∑ i ∈ s, d i * I i * Y i| ≤
      δ * ∑ i ∈ s, d i * U i := by
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (hd i hi)]
  calc
    _ ≤ d i * |A i - I i| * 1 :=
      mul_le_mul_of_nonneg_left (hy i hi) (mul_nonneg (hd i hi) (abs_nonneg _))
    _ ≤ d i * (δ * U i) := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left (ha i hi) (hd i hi)
    _ = _ := by ring

/-- Fixed conductor support and a summable majorant on each finite family.
I denotes the exact indicator. U is the dominating conductor test. -/
structure Cutoff (s : ℕ → Finset ι) (d I : ℕ → ι → ℝ)
    (A : ℕ → ℕ → ι → ℝ) where
  U : ℕ → ι → ℝ
  δ : ℕ → ℝ
  C : ℝ
  positive : ∀ k, ∀ i ∈ s k, 0 ≤ d k i
  approx : ∀ n k, ∀ i ∈ s k, |A n k i - I k i| ≤ δ n * U k i
  nonneg : ∀ n, 0 ≤ δ n
  small : Tendsto δ atTop (𝓝 0)
  bounded : ∀ᶠ k in atTop, ∑ i ∈ s k, d k i * U k i ≤ C

variable {s : ℕ → Finset ι} {d I : ℕ → ι → ℝ} {A : ℕ → ℕ → ι → ℝ}

theorem Cutoff.error (H : Cutoff s d I A) (n : ℕ) :
    ∀ᶠ k in atTop, ∀ Y : ι → ℝ, (∀ i ∈ s k, |Y i| ≤ 1) →
    |(∑ i ∈ s k, d k i * A n k i * Y i) - ∑ i ∈ s k, d k i * I k i * Y i| ≤
      H.δ n * H.C := by
  filter_upwards [H.bounded] with k hk
  intro Y hy
  exact (cutoff_bound _ _ _ _ _ _ (H.positive k) hy (H.approx n k)).trans
    (mul_le_mul_of_nonneg_left hk (H.nonneg n))

theorem Cutoff.mass (H : Cutoff s d I A) {B : ℕ → ℝ} {b : ℝ}
    (hb : Tendsto B atTop (𝓝 b))
    (h : ∀ n, Tendsto (fun k => ∑ i ∈ s k, d k i * A n k i) atTop (𝓝 (B n))) :
    Tendsto (fun k => ∑ i ∈ s k, d k i * I k i) atTop (𝓝 b) := by
  have he := H.small.mul_const H.C
  rw [zero_mul] at he
  refine pass_mass hb he h fun n => ?_
  filter_upwards [H.error n] with k hk
  simpa using hk (fun _ => 1) (by simp)

theorem Cutoff.event (H : Cutoff s d I A) {B : ℕ → ℝ} {b u : ℝ}
    (hit : ℕ → ι → Prop) [∀ k, DecidablePred (hit k)]
    (hu : 0 < u) (hb : Tendsto B atTop (𝓝 (2*b)))
    (h : ∀ θ : ℝ, 0 < θ → θ < u → ∀ n,
      Lower (fun k => ∑ i ∈ s k, d k i * A n k i * (if hit k i then 1 else 0))
        (B n/2*θ/(1+θ))) :
    Lower (fun k => ∑ i ∈ s k, d k i * I k i * (if hit k i then 1 else 0))
      (b*u/(1+u)) := by
  have he := H.small.mul_const H.C
  rw [zero_mul] at he
  refine harmonic (g := fun _ n k => ∑ i ∈ s k,
    d k i * A n k i * (if hit k i then 1 else 0)) hu hb he h fun _ _ _ n => ?_
  filter_upwards [H.error n] with k hk
  have hh := (abs_le.mp (hk (fun i => if hit k i then 1 else 0)
    (by intro i _; dsimp only; split <;> norm_num))).2
  exact sub_le_comm.mp hh

end QuadraticTwists.Hilbert.Density
