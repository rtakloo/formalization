import QuadraticTwists.LogLimit

/-! # Square and signed linear insertions in Lemma 16.1 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Offset
open Finset Real Filter Topology Sieve TraceError ShortGaussian WalkTrace Gaussian Transfer MeasureTheory
open LinearGaussian

variable (J : ℕ → Instance) (P : Finset ℕ) (R : Pair) {a : ℝ}
    (E : PrimeEstimates) (d : MixedInput.AdditiveDavenport)
    (hp : ∀ p ∈ P, Nat.Prime p) (hP : ∀ k, forbidden (J k) P = P)
    (hw : Tendsto (fun k => K (J k)) atTop atTop) (ha : 0 < a) (ha' : a < 1/3)
    (hd : ∀ k, (J k).D = (J 0).D) (hsig : ∀ k, sign (J k).F (J k).D = 1)
    (h₁ : R.D₁.q.primeFactors ⊆ P) (h₂ : R.D₂.q.primeFactors ⊆ P)
    (H : SquareTrace.External) (F : Active.Fourier)
    (hω : ∀ k t, 0 < weight (J k).F t) (D : Ramanujan)
    (G : Cube P → ℝ) (hg : Continuous G)

include E d hp hP hw ha ha' hd hsig h₁ h₂ H F

theorem square_basis : SquareTests J P R a :=
  square_tests J P R E H F hp ha ha' hw hsig hd
    (square_stable J P R E d hp hP hw ha hd h₁ h₂)

include hω D hg

theorem square_moments (i j : ℕ) :
    Tendsto (fun k => mean (J k).F (fun t => G (coords P hp D (J k).F t) *
      ((box (J k) P a).value t ^ 2 * (Z J P R.D₁ k t ^ i * Z J P R.D₂ k t ^ j)))) atTop
      (𝓝 ((1+1/a)*(wick i*wick j) * (∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)))) :=
  square_continuous J P R H.first.petersson H.hecke hw hp hω D G hg
    (square_basis J P R E d hp hP hw ha ha' hd hsig h₁ h₂ H F) i j

theorem square_polynomial (U : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ) :
    Tendsto (fun k => mean (J k).F (fun t => G (coords P hp D (J k).F t) *
      ((box (J k) P a).value t ^ 2 *
        ∑ r ∈ U, c r * (Z J P R.D₁ k t ^ r.1 * Z J P R.D₂ k t ^ r.2)))) atTop
        (𝓝 ((1+1/a) * (∑ r ∈ U, c r * (wick r.1 * wick r.2)) *
          (∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)))) := by
  have ht := tendsto_finset_sum U (fun r _ =>
    (square_moments J P R E d hp hP hw ha ha' hd hsig h₁ h₂ H F hω D G hg r.1 r.2).const_mul (c r))
  rw [Finset.mul_sum,sum_mul]
  have he (r : ℕ × ℕ) (x : ℝ) :
      c r * ((1+1/a)*(wick r.1*wick r.2)*x) = (1+1/a)*(c r*(wick r.1*wick r.2))*x := by ring
  simp only [he] at ht
  apply ht.congr
  intro k
  simp only [mean,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem square_windows (M : MethodOfMoments) (hG : ∀ v, 0 ≤ G v)
    (I : Gaussian.Box) (ξ : ℝ) (hi : Valid I ξ) :
    Tendsto (fun k => ∑ t ∈ region (Z J P R.D₁) (Z J P R.D₂) I ξ k,
      weight (J k).F t * G (coords P hp D (J k).F t) * (box (J k) P a).value t ^ 2) atTop
      (𝓝 (((1+1/a)*(∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate))) * limitMass I ξ)) :=
  square_rectangles P J R E H F hp ha ha' hw hsig hd hω D G hg hG
    (square_stable J P R E d hp hP hw ha hd h₁ h₂) M I ξ hi

theorem signed_windows (M : MethodOfMoments) (hG : ∀ v, 0 ≤ G v)
    (I : Gaussian.Box) (ξ : ℝ) (hi : Valid I ξ) :
    Tendsto (fun k => ∑ t ∈ region (Z J P R.D₁) (Z J P R.D₂) I ξ k,
      weight (J k).F t * G (coords P hp D (J k).F t) * (box (J k) P a).value t) atTop
      (𝓝 ((∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)) * limitMass I ξ)) :=
  linear_rectangles J P R E d hp hP hw ha ha' hd hsig h₁ h₂ H F hω D G hg M hG
    (square_basis J P R E d hp hP hw ha ha' hd hsig h₁ h₂ H F) I ξ hi

omit hP hw ha' hd hsig h₁ h₂ H F hω D hg in
theorem comparisons_iff_mixed (U : ℕ → Pair)
    (hK : Tendsto (fun k => K (first (U k))) atTop atTop)
    (hX : ∀ k, (U k).D₁ = (U 0).D₁) (hY : ∀ k, (U k).D₂ = (U 0).D₂)
    (hf : ∀ k, forbidden (first (U k)) P = P) (hg' : ∀ k, forbidden (second (U k)) P = P) :
    Comparisons U P a ↔ mixedUnit (U 0).D₁ (U 0).D₂ P U a := by
  have hs (I : Instance) (h : forbidden I P = P) : I.D.q.primeFactors ⊆ P := by
    rw [forbidden_eq] at h
    exact fun p hm => h ▸ mem_union_right P hm
  have hx : (U 0).D₁.q.primeFactors ⊆ P := hs _ (hf 0)
  have hy : (U 0).D₂.q.primeFactors ⊆ P := hs _ (hg' 0)
  have he := mixed_stable_iff_unit (a := a) (U 0).D₁ (U 0).D₂ P U hX hY
  exact ⟨fun h => he.mp h.xw,fun h =>
    ⟨square_stable (Joint.left U) P (U 0) E d hp hf hK ha hX hx hy,
     square_stable (Joint.right U) P (U 0) E d hp hg' hK ha hY hx hy,he.mpr h⟩⟩

end QuadraticTwists.Arithmetic.Joint.Offset
