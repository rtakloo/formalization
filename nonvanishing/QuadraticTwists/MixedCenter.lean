import QuadraticTwists.MixedClip
import QuadraticTwists.LocalMoments

/-! # Mixed Hecke moments, continuous tests and clipped covariance

The two single-twist square estimates control the cost of approximating
a continuous local test. The mixed harmonic limits are needed only at
individual Hecke indices supported on the prescribed primes. -/

noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open Real Finset Filter Topology TraceError Instance Transfer MeasureTheory

/-- The mixed part of Proposition 12.1 at individual local indices. -/
def MixedMeans (R : ℕ → Pair) (P : Finset ℕ) (a : ℝ) : Prop :=
  ∀ r : ℕ, LocalIndex P r → Tendsto (fun k =>
    let A := box (Joint.first (R k)) P a
    let B := box (Joint.second (R k)) P a
    mean (R k).F (fun i => eigen (R k).F i r * (A.value i * B.value i)))
      atTop (𝓝 (if r = 1 then 1 else 0))

private def mixedResidual (R : ℕ → Pair) (P : Finset ℕ) (a : ℝ)
    (k : ℕ) (i : Fin (R k).F.d) :=
  (box (Joint.first (R k)) P a).value i * (box (Joint.second (R k)) P a).value i - 1

private theorem center_mixed (R : ℕ → Pair) (P : Finset ℕ) {a : ℝ}
    (H : Petersson.Inputs) (hw : Tendsto (fun k => K (Joint.left R k)) atTop atTop)
    (hm : MixedMeans R P a) :
    ∀ (S : Finset ℕ) (c : ℕ → ℝ), (∀ s ∈ S, LocalIndex P s) →
      Tendsto (fun k => mean (R k).F (fun i =>
        (∑ s ∈ S, c s * eigen (R k).F i s) * mixedResidual R P a k i)) atTop (𝓝 0) := by
  intro S c hs
  have ht (s : ℕ) (h : s ∈ S) :
      Tendsto (fun k => mean (R k).F (fun i => eigen (R k).F i s * mixedResidual R P a k i))
        atTop (𝓝 0) := by
    have hdiff := (hm s (hs s h)).sub (center_trace (Joint.left R) H hw (hs s h).1)
    rw [sub_self] at hdiff
    apply hdiff.congr
    intro k
    simp only [mixedResidual, mean, Joint.left, Joint.first, mul_sub, mul_one, sum_sub_distrib]
  have hsum := tendsto_finset_sum S (fun s h => (ht s h).const_mul (c s))
  simp only [mul_zero, sum_const_zero] at hsum
  apply hsum.congr
  intro k
  unfold mean
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem mixed_center_bound (R : ℕ → Pair) {a : ℝ} (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (D : Ramanujan) (hω : ∀ k i, 0 < weight (R k).F i)
    (E : PrimeEstimates) (H : SquareTrace.External) (F : Active.Fourier)
    (ha : 0 < a) (ha' : a < 1/3)
    (hw : Tendsto (fun k => K (Joint.left R k)) atTop atTop)
    (hl : Tendsto (fun k => log ((R k).D₁.q:ℝ) / log (K (Joint.left R k))) atTop (𝓝 0))
    (hr : Tendsto (fun k => log ((R k).D₂.q:ℝ) / log (K (Joint.right R k))) atTop (𝓝 0)) :
    ∃ A : ℝ, ∀ᶠ k in atTop, mean (R k).F (fun i => |mixedResidual R P a k i|) ≤ A := by
  have h₁ := (continuous_moments (Joint.left R) P hp D hω E H F ha ha' hw
    (Eventually.of_forall fun k => (R k).admissible₁) hl (fun _ => 1) continuous_const).2
  have h₂ := (continuous_moments (Joint.right R) P hp D hω E H F ha ha' hw
    (Eventually.of_forall fun k => (R k).admissible₂) hr (fun _ => 1) continuous_const).2
  have hm := center_trace (Joint.left R) H.first.petersson hw (show 0 < (1:ℕ) by decide)
  simp only [eigen_one, if_pos rfl] at hm
  simp only [one_mul] at h₁ h₂
  have ht := (h₁.add h₂).add hm
  let m := (∫ _ : Cube P, (1:ℝ) ∂(Measure.pi fun _ : ↥P => satoTate)) * (1 + 1/a)
  refine ⟨m+m+1+1, ?_⟩
  filter_upwards [ht.eventually (ge_mem_nhds (lt_add_one (m+m+1)))] with k hk
  refine le_trans ?_ hk
  dsimp only [mean, Joint.left, Joint.right, Joint.first, Joint.second]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hx (x y : ℝ) : |x*y-1| ≤ x^2 + y^2 + 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x+y), sq_nonneg (x-y)]
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (hx _ _) (hω k i).le

/-- Proposition 12.1 for an arbitrary continuous test, conditional on the
mixed limits for each single Hecke polynomial of the local basis. -/
theorem continuous_mixed (R : ℕ → Pair) {a : ℝ} (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (D : Ramanujan) (hω : ∀ k i, 0 < weight (R k).F i)
    (E : PrimeEstimates) (H : SquareTrace.External) (F : Active.Fourier)
    (ha : 0 < a) (ha' : a < 1/3)
    (hw : Tendsto (fun k => K (Joint.left R k)) atTop atTop)
    (hl : Tendsto (fun k => log ((R k).D₁.q:ℝ) / log (K (Joint.left R k))) atTop (𝓝 0))
    (hr : Tendsto (fun k => log ((R k).D₂.q:ℝ) / log (K (Joint.right R k))) atTop (𝓝 0))
    (hm : MixedMeans R P a) (G : Cube P → ℝ) (hg : Continuous G) :
    Tendsto (fun k =>
      let A := box (Joint.first (R k)) P a
      let B := box (Joint.second (R k)) P a
      mean (R k).F (fun i => G (coords P hp D (R k).F i) * (A.value i * B.value i)))
      atTop (𝓝 (∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate))) := by
  letI := satoTate_probability
  have hv := harmonic_vertical (Joint.left R) P hp D H.hecke H.first.petersson hw hω
    satoTate satoTate_ortho G hg
  simp only [mul_one] at hv
  have hb := mixed_center_bound R P hp D hω E H F ha ha' hw hl hr
  have ht := (approx_centered (Joint.left R) P hω _ (approximate_cube P hp D H.hecke G hg)
    _ hb (center_mixed R P H.first.petersson hw hm)).add hv
  rw [zero_add] at ht
  refine ht.congr fun k => ?_
  dsimp only [mean, mixedResidual, Joint.left, Joint.first]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- At the projection length the normalized clipped covariance is one for
any fixed set of local primes containing the places of the truncation. -/
theorem clipped_mixed_on (R : ℕ → Pair) (E : PrimeEstimates)
    (H : SquareTrace.External) (F : Active.Fourier)
    (T : Inputs (fun k => (R k).F)) (D : Ramanujan)
    {j : ℕ} (hj : 0 < j) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hsub : places j ⊆ P)
    (hw : Tendsto (fun k => K (Joint.left R k)) atTop atTop)
    (hl : Tendsto (fun k => log ((R k).D₁.q:ℝ) / log (K (Joint.left R k))) atTop (𝓝 0))
    (hr : Tendsto (fun k => log ((R k).D₂.q:ℝ) / log (K (Joint.right R k))) atTop (𝓝 0))
    (hm : MixedMeans R P Projection.θ) :
    Joint.Cov R (fun k => tilted (R k).F j (T.pos k)) (Joint.LeftV R P) (Joint.RightV R P) 1 := by
  have ha : 0 < Projection.θ := by norm_num [Projection.θ]
  have ha' : Projection.θ < 1/3 := by norm_num [Projection.θ]
  have hb := mixed_center_bound R P hp D T.pos E H F ha ha' hw hl hr
  have ht := (clip_center_on (Joint.left R) hj P hp hsub T H.hecke D _ hb
    (center_mixed R P H.first.petersson hw hm)).add_const 1
  rw [zero_add] at ht
  refine ht.congr fun k => ?_
  let μ := tilted (R k).F j (T.pos k)
  let v := Joint.LeftV R P k
  let w := Joint.RightV R P k
  change μ.avg (fun i => v i * w i - 1) + 1 = μ.avg (fun i => v i * w i)
  rw [centered_avg, sub_add_cancel]

end QuadraticTwists.Arithmetic.Sieve
