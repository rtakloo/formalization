import QuadraticTwists.MovingDiagonal

/-! # Gaussian moments of a nonnegative quadratic test in §18 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Sieve Finset Real Filter Topology TraceError PrimeMoment ShortGaussian Gaussian Transfer
variable (J : ℕ → Instance) (P : Finset ℕ) {δ M a : ℝ}
    (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (hd : 0 ≤ δ) (hm : 0 < M) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) (ha : 0 < a)
include E hp hd hm hw hq ha
variable (ha' : a < (1-2*δ)/3) (hsig : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (H : SquareTrace.External) (F : Active.Fourier)
    {y : ℕ → ℕ → ℝ} (hy : ∀ k p, |y k p| = |movingRow J k p|)
    (hr : WickRows J P (shortSet J P a) (movingRow J) y)
include ha' hsig H F hy hr
open MeasureTheory

variable (hω : ∀ k t, 0 < weight (J k).F t) (D : Ramanujan)
    (G : Cube P → ℝ) (hg : Continuous G)
include hω D hg

theorem padded_mixed (i j : ℕ) :
    Tendsto (fun k => mean (J k).F (fun t => G (coords P hp D (J k).F t) *
      (padded J P δ a k t * monomial J (shortSet J P a) (movingRow J) y i j k t))) atTop
        (𝓝 (ceilingTwo δ a * (wick i * wick j) *
          (∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)))) := by
  have hs : LocalIndex P 1 := ⟨one_pos,fun p h h' => (h.not_dvd_one h').elim⟩
  have h₀ := padded_basis J P E hp hd hm hw hq ha ha' hsig H F hy hr 0 0 1 hs
  have h₂ := padded_basis J P E hp hd hm hw hq ha ha' hsig H F hy hr (i*2) (j*2) 1 hs
  simp only [eigen_one,one_mul,if_true,monomial,pow_zero,mul_one] at h₀
  simp only [eigen_one,one_mul,if_true,monomial,pow_mul,← mul_pow] at h₂
  let V := fun k t => √(padded J P δ a k t)
  let m := monomial J (shortSet J P a) (movingRow J) y i j
  have he (k t) : V k t ^ 2 = padded J P δ a k t :=
    sq_sqrt (add_nonneg (sq_nonneg _) (le_max_right _ _))
  have hb : BoundedRow J (fun k t => V k t ^ 2) :=
    square_bounded J V (by simpa only [he] using h₀)
  have hc : BoundedRow J (fun k t => (V k t * m k t)^2) :=
    square_bounded J (fun k t => V k t * m k t)
      (by simpa only [mul_pow,he,m,monomial] using h₂)
  have ht := product_bounded J V (fun k t => V k t * m k t) hω hb hc
  simp only [← mul_assoc,← sq,he] at ht
  exact test_continuous J H.first.petersson hw hω H.hecke D P hp _ _ ht
    (padded_basis J P E hp hd hm hw hq ha ha' hsig H F hy hr i j) G hg

def residual (J : ℕ → Instance) (P : Finset ℕ) (δ a r : ℝ) (k : ℕ) (t : Fin (J k).F.d) :=
  (1-r*(box (J k) P a).value t)^2 + r^2 * pad J P δ a k

def residualMean (δ a r : ℝ) := 1 - 2*r + r^2 * ceilingTwo δ a

theorem residual_mixed (r : ℝ) (i j : ℕ) :
    Tendsto (fun k => mean (J k).F (fun t => G (coords P hp D (J k).F t) *
      (residual J P δ a r k t * monomial J (shortSet J P a) (movingRow J) y i j k t))) atTop
        (𝓝 (residualMean δ a r * (∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)) *
          (wick i * wick j))) := by
  have h₀ := continuous_wick H.first.petersson H.hecke hw hr hω D hp i j G hg
  have h₁ := linear_mixed J P E hp hd hm hw hq ha ha' hsig H F hω D G hg hy hr i j
  have h₂ := padded_mixed J P E hp hd hm hw hq ha ha' hsig H F hy hr hω D G hg i j
  have ht := (h₀.sub (h₁.const_mul (2*r))).add (h₂.const_mul (r^2))
  let m := ∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)
  let w := wick i * wick j
  rw [show residualMean δ a r * m * w = w*m-2*r*(w*m)+r^2*(ceilingTwo δ a*w*m) by unfold residualMean; ring]
  apply ht.congr
  intro k
  simp only [mean,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by unfold residual padded; ring

end QuadraticTwists.Arithmetic.Joint.LogTilt
