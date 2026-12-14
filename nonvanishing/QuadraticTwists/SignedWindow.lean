import QuadraticTwists.LinearWick

/-! # Isolating the square-mollifier input for signed windows in §16 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LinearGaussian
open Sieve TraceError Transfer Filter Topology MeasureTheory Finset Gaussian ShortGaussian
open scoped Classical

variable (J : ℕ → Instance) (P : Finset ℕ) (R : Pair) {a : ℝ}
    (E : PrimeEstimates) (d : MixedInput.AdditiveDavenport)
    (hp : ∀ p ∈ P, Nat.Prime p) (hP : ∀ k, forbidden (J k) P = P)
    (hw : Tendsto (fun k => K (J k)) atTop atTop) (ha : 0 < a) (ha' : a < 1/3)
    (hd : ∀ k, (J k).D = (J 0).D) (hsig : ∀ k, sign (J k).F (J k).D = 1)
    (h₁ : R.D₁.q.primeFactors ⊆ P) (h₂ : R.D₂.q.primeFactors ⊆ P)
    (H : SquareTrace.External) (F : Active.Fourier)
    (hω : ∀ k t, 0 < weight (J k).F t) (D : Ramanujan)
    (G : Cube P → ℝ) (hg : Continuous G)

def SquareTests (a : ℝ) : Prop :=
  ∀ i j s : ℕ, LocalIndex P s → Tendsto (fun k =>
    mean (J k).F (fun t => eigen (J k).F t s *
      ((box (J k) P a).value t ^ 2 * (Z J P R.D₁ k t ^ i * Z J P R.D₂ k t ^ j)))) atTop
      (𝓝 (if s = 1 then (1+1/a)*(wick i*wick j) else 0))

/-- Absolute bounds for a signed monomial times V² follow from the same
basis estimates at twice the degree and at degree zero. -/
theorem square_continuous (H₀ : Petersson.Inputs) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hp : ∀ p ∈ P, Nat.Prime p) (hω : ∀ k t, 0 < weight (J k).F t)
    (D : Ramanujan) (G : Cube P → ℝ) (hg : Continuous G)
    (hs : SquareTests J P R a) (i j : ℕ) :
    Tendsto (fun k => mean (J k).F (fun t => G (coords P hp D (J k).F t) *
      ((box (J k) P a).value t ^ 2 * (Z J P R.D₁ k t ^ i * Z J P R.D₂ k t ^ j)))) atTop
      (𝓝 ((1+1/a)*(wick i*wick j) * (∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)))) := by
  have he : LocalIndex P 1 := ⟨one_pos,fun p hp hd => (hp.not_dvd_one hd).elim⟩
  have h₀ := hs 0 0 1 he
  have h₂ := hs (i*2) (j*2) 1 he
  simp only [eigen_one,one_mul,if_true,pow_zero,mul_one] at h₀
  simp only [eigen_one,one_mul,if_true,pow_mul,← mul_pow] at h₂
  let v := fun k => (box (J k) P a).value
  let m := fun k t => Z J P R.D₁ k t ^ i * Z J P R.D₂ k t ^ j
  have hb := product_bounded J v (fun k t => v k t * m k t) hω
    (square_bounded J v h₀) (square_bounded J _ h₂)
  simp only [← mul_assoc,← sq] at hb
  exact test_continuous J H₀ hw hω hh D P hp _ _ hb (hs i j) G hg

include E d hp hP hw ha ha' hd hsig h₁ h₂ H F hω D hg

/-- Given just the square moments on the Hecke basis, recover the
bounded open rectangle limit with a single signed mollifier. -/
theorem linear_rectangles (M : MethodOfMoments) (hG : ∀ v, 0 ≤ G v)
    (hs : SquareTests J P R a) (I : Gaussian.Box) (ξ : ℝ) (hi : Valid I ξ) :
    Tendsto (fun k => ∑ t ∈ region (Z J P R.D₁) (Z J P R.D₂) I ξ k,
      weight (J k).F t * G (coords P hp D (J k).F t) * (box (J k) P a).value t) atTop
      (𝓝 ((∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)) * limitMass I ξ)) := by
  let m := ∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)
  let μ := fun k => uniform (J k).F
  let f := fun k (t : Fin (J k).F.d) =>
    Real.sqrt (((J k).F.d:ℝ) * (weight (J k).F t * G (coords P hp D (J k).F t)))
  let v := fun k => (box (J k) P a).value
  let g := fun k t => f k t * v k t
  have hf (k : ℕ) (t : Fin (J k).F.d) :
      (μ k).w t * (f k t)^2 = weight (J k).F t * G (coords P hp D (J k).F t) := by
    have hn : (0:ℝ) < (J k).F.d := by exact_mod_cast (J k).F.positive
    unfold μ f
    simp only [uniform]
    rw [Real.sq_sqrt (mul_nonneg hn.le (mul_nonneg (hω k t).le (hG _))),
      ← mul_assoc,div_mul_cancel₀ _ hn.ne',one_mul]
  have hv (k : ℕ) (t : Fin (J k).F.d) :
      (μ k).w t * (f k t * g k t) = weight (J k).F t * G (coords P hp D (J k).F t) * v k t := by
    unfold g
    rw [← mul_assoc (f k t),← sq,← mul_assoc,hf]
  have h₀ : Mixed μ (Z J P R.D₁) (Z J P R.D₂) (square f) m := by
    intro i j
    have ht := ShortGaussian.moments J R P E d H.first.petersson H.hecke hw hp h₁ h₂ hω D G hg i j
    rw [mul_comm (wick i * wick j)] at ht
    apply ht.congr
    intro k
    simp only [Law.avg,mean,mon,square,← mul_assoc,hf]
  have hsq : Mixed μ (Z J P R.D₁) (Z J P R.D₂) (square g) ((1+1/a)*m) := by
    intro i j
    have ht := square_continuous J P R H.first.petersson H.hecke hw hp hω D G hg hs i j
    rw [mul_right_comm (1+1/a)] at ht
    apply ht.congr
    intro k
    simp only [Law.avg,mean,mon,square,g,mul_pow,← mul_assoc,hf,v]
  have h₁' : Mixed μ (Z J P R.D₁) (Z J P R.D₂) (prod f g) m := by
    intro i j
    have ht := linear_moments J P R E d hp hP hw ha ha' hd hsig h₁ h₂ H F hω D G hg i j
    rw [mul_comm (wick i * wick j)] at ht
    apply ht.congr
    intro k
    simp only [Law.avg,mean,mon,Gaussian.prod]
    refine sum_congr rfl fun t _ => ?_
    rw [← mul_assoc ((μ k).w t),hv]; unfold v; ring
  have ht := h₀.signed hsq h₁' M I ξ hi
  simpa only [restricted,Gaussian.prod,hv,v] using ht

end QuadraticTwists.Arithmetic.Joint.LinearGaussian

