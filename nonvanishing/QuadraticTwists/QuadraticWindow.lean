import QuadraticTwists.QuadraticWick

/-! # From the scalar comparisons to the quadratic Gaussian limits -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.WalkTrace
open Finset Real Filter Topology Sieve TraceError ShortGaussian Gaussian Transfer MeasureTheory
open LinearGaussian

variable (U : ℕ → Pair) (P : Finset ℕ) {a : ℝ}

def X (k : ℕ) := (box (first (U k)) P a).value
def W (k : ℕ) := (box (second (U k)) P a).value

def powers (i j k : ℕ) (t : Fin (U k).F.d) :=
  ShortGaussian.Z (Joint.left U) P (U 0).D₁ k t ^ i *
  ShortGaussian.Z (Joint.left U) P (U 0).D₂ k t ^ j

variable (E : PrimeEstimates) (H : SquareTrace.External) (F : Active.Fourier)
    (d : MixedInput.AdditiveDavenport)
    (hp : ∀ p ∈ P, Nat.Prime p) (ha : 0 < a) (ha' : a < 1/3)
    (hw : Tendsto (fun k => K (first (U k))) atTop atTop)
    (h₁ : ∀ k, (U k).D₁ = (U 0).D₁) (h₂ : ∀ k, (U k).D₂ = (U 0).D₂)
    (hf : ∀ k, forbidden (first (U k)) P = P) (hg : ∀ k, forbidden (second (U k)) P = P)
    (hω : ∀ k t, 0 < weight (U k).F t) (D : Ramanujan)
    (G : Cube P → ℝ) (hc : Continuous G)

/-- Only finite main-term comparisons, one for each quadratic product. -/
structure Comparisons (a : ℝ) : Prop where
  xx : Stable (Joint.left U) (Joint.left U) P a (U 0).D₁ (U 0).D₂
    (fun k => squareMain (first (U k)))
  ww : Stable (Joint.right U) (Joint.right U) P a (U 0).D₁ (U 0).D₂
    (fun k => squareMain (second (U k)))
  xw : Stable (Joint.left U) (Joint.right U) P a (U 0).D₁ (U 0).D₂
    (fun k => mixedMain (U k))

include E H F hp ha ha' hw h₁ h₂

theorem both_squares (h : Comparisons U P a) :
    SquareTests (Joint.left U) P (U 0) a ∧ SquareTests (Joint.right U) P (U 0) a :=
  ⟨square_tests (Joint.left U) P (U 0) E H F hp ha ha' hw
      (fun k => (U k).admissible₁) h₁ h.xx,
    square_tests (Joint.right U) P (U 0) E H F hp ha ha' hw
      (fun k => (U k).admissible₂) h₂ h.ww⟩

include d hf hg hω D hc

theorem mixed_continuous (h : Comparisons U P a) (i j : ℕ) :
    Tendsto (fun k => mean (U k).F (fun t => G (coords P hp D (U k).F t) *
      (X U P (a := a) k t * W U P (a := a) k t * powers U P i j k t))) atTop
      (𝓝 (wick i * wick j * (∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)))) := by
  obtain ⟨hx,hw'⟩ := both_squares U P E H F hp ha ha' hw h₁ h₂ h
  have he : LocalIndex P 1 := ⟨one_pos,fun p hp hd => (hp.not_dvd_one hd).elim⟩
  have hz := hx (i*2) (j*2) 1 he
  have hv := hw' 0 0 1 he
  simp only [eigen_one,one_mul,if_true,pow_mul,← mul_pow] at hz
  simp only [eigen_one,one_mul,if_true,pow_zero,mul_one] at hv
  let v := X U P (a := a)
  let w := W U P (a := a)
  have hb := product_bounded (Joint.left U) (fun k t => v k t * powers U P i j k t)
    w hω (square_bounded _ _ hz) (square_bounded _ _ hv)
  have hm := mixed_tests P (U 0).D₁ (U 0).D₂ i j U E H F d hp ha ha' hw h₁ h₂ hf hg h.xw
  have hb' : BoundedRow (Joint.left U) (fun k t => v k t * w k t * powers U P i j k t) := by
    simpa only [mul_right_comm (v _ _) (powers U P i j _ _)] using hb
  exact test_continuous (Joint.left U) H.first.petersson hw hω H.hecke D P hp _ _ hb' hm G hc

theorem mixed_rectangles (h : Comparisons U P a) (M : MethodOfMoments)
    (hG : ∀ v, 0 ≤ G v) (I : Gaussian.Box) (ξ : ℝ) (hi : Valid I ξ) :
    Tendsto (fun k => ∑ t ∈ region (ShortGaussian.Z (Joint.left U) P (U 0).D₁)
      (ShortGaussian.Z (Joint.left U) P (U 0).D₂) I ξ k,
      weight (U k).F t * G (coords P hp D (U k).F t) *
        (X U P (a := a) k t * W U P (a := a) k t)) atTop
      (𝓝 ((∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)) * limitMass I ξ)) := by
  obtain ⟨hx,hw'⟩ := both_squares U P E H F hp ha ha' hw h₁ h₂ h
  let v := X U P (a := a)
  let w := W U P (a := a)
  let μ := fun k => uniform (U k).F
  let ρ := fun k t => weight (U k).F t * G (coords P hp D (U k).F t)
  let f := fun k t => √(((U k).F.d:ℝ) * ρ k t)
  let m := ∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)
  let x := ShortGaussian.Z (Joint.left U) P (U 0).D₁
  let y := ShortGaussian.Z (Joint.left U) P (U 0).D₂
  have hwf (k : ℕ) (t : Fin (U k).F.d) : (μ k).w t * f k t ^ 2 = ρ k t := by
    have hn : (0:ℝ) < (U k).F.d := by exact_mod_cast (U k).F.positive
    have hr : 0 ≤ ρ k t := mul_nonneg (hω k t).le (hG _)
    simp only [μ,uniform,f,sq_sqrt (mul_nonneg hn.le hr),← mul_assoc,
      div_mul_cancel₀ _ hn.ne',one_mul]
  have aux (u : ∀ k, Fin (U k).F.d → ℝ)
      (hu : ∀ i j, Tendsto (fun k => mean (U k).F (fun t => G (coords P hp D (U k).F t) *
        (u k t ^ 2 * powers U P i j k t))) atTop (𝓝 ((1+1/a)*(wick i*wick j)*m))) :
      Mixed μ x y (Gaussian.square (fun k t => f k t * u k t)) ((1+1/a)*m) := by
    intro i j
    have ht := hu i j
    rw [mul_right_comm (1+1/a)] at ht
    apply ht.congr
    intro k
    simp only [Law.avg,mean,mon,Gaussian.square,mul_pow,← mul_assoc,hwf,ρ,powers,x,y]
  have hv := aux v (square_continuous (Joint.left U) P (U 0) H.first.petersson H.hecke
    hw hp hω D G hc hx)
  have hu := aux w (square_continuous (Joint.right U) P (U 0) H.first.petersson H.hecke
    hw hp hω D G hc hw')
  have he (k : ℕ) (t : Fin (U k).F.d) :
      (μ k).w t * (f k t * v k t * (f k t * w k t)) = ρ k t * (v k t * w k t) := by
    rw [← hwf]; ring
  have hl : Mixed μ x y (Gaussian.prod (fun k t => f k t * v k t)
      (fun k t => f k t * w k t)) m := by
    intro i j
    have ht := mixed_continuous U P E H F d hp ha ha' hw h₁ h₂ hf hg hω D G hc h i j
    rw [mul_comm (wick i * wick j)] at ht
    apply ht.congr
    intro k
    unfold Law.avg mean
    refine sum_congr rfl fun t _ => ?_
    rw [← mul_assoc ((μ k).w t),Gaussian.prod,he]
    unfold ρ v w mon x y powers
    ring
  simpa only [restricted,Gaussian.prod,he,ρ,v,w] using hv.signed hu hl M I ξ hi



omit E H F hp ha ha' hw h₁ h₂ d hf hg hω D hc in
/-- One square comparison alone suffices for its own rectangle limit. -/
theorem square_rectangles (J : ℕ → Instance) (R : Pair)
    (E : PrimeEstimates) (H : SquareTrace.External) (F : Active.Fourier)
    (hp : ∀ p ∈ P, Nat.Prime p) (ha : 0 < a) (ha' : a < 1/3)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hsig : ∀ k, sign (J k).F (J k).D = 1) (hd : ∀ k, (J k).D = (J 0).D)
    (hω : ∀ k t, 0 < weight (J k).F t) (D : Ramanujan)
    (G : Cube P → ℝ) (hc : Continuous G) (hG : ∀ v, 0 ≤ G v)
    (h : Stable J J P a R.D₁ R.D₂ (fun k => squareMain (J k)))
    (M : MethodOfMoments) (I : Gaussian.Box) (ξ : ℝ) (hi : Valid I ξ) :
    Tendsto (fun k => ∑ t ∈ region (ShortGaussian.Z J P R.D₁) (ShortGaussian.Z J P R.D₂) I ξ k,
      weight (J k).F t * G (coords P hp D (J k).F t) * (box (J k) P a).value t ^ 2) atTop
      (𝓝 (((1+1/a)*(∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate))) * limitMass I ξ)) := by
  have hs := square_tests J P R E H F hp ha ha' hw hsig hd h
  let f := fun k (t : Fin (J k).F.d) =>
    ((J k).F.d:ℝ) * (weight (J k).F t * G (coords P hp D (J k).F t) *
      (box (J k) P a).value t ^ 2)
  let μ := fun k => uniform (J k).F
  have he (k : ℕ) (t : Fin (J k).F.d) :
      (μ k).w t * f k t = weight (J k).F t * G (coords P hp D (J k).F t) *
        (box (J k) P a).value t ^ 2 := by
    have hn : (0:ℝ) < (J k).F.d := by exact_mod_cast (J k).F.positive
    simp only [μ,uniform,f,← mul_assoc,div_mul_cancel₀ _ hn.ne',one_mul]
  have hm : Mixed μ (ShortGaussian.Z J P R.D₁) (ShortGaussian.Z J P R.D₂) f
      ((1+1/a)*(∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate))) := by
    intro i j
    have ht := square_continuous J P R H.first.petersson H.hecke hw hp hω D G hc hs i j
    rw [mul_right_comm (1+1/a)] at ht
    apply ht.congr
    intro k
    simp only [Law.avg,mean,mon,← mul_assoc,he]
  have hf' : ∀ k t, 0 ≤ f k t :=
    fun k t => mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg (hω k t).le (hG _)) (sq_nonneg _))
  simpa only [restricted,he] using hm.positive M hf' I ξ hi

end QuadraticTwists.Arithmetic.Joint.WalkTrace
