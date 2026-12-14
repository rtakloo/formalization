import QuadraticTwists.IntervalMoments

/-! # Lemma 16.1 for both twists, including unbounded and degenerate intervals -/
noncomputable section
namespace QuadraticTwists.Gaussian

variable {n : ℕ → ℕ} {x y ρ v w : Vector n} {m b : ℝ}

/-- Both limits for the six weights in Lemma 16.1. -/
structure SixLimits (x y ρ v w : Vector n) (m b : ℝ) : Prop where
  plain : LawLimit x y ρ m
  first : LawLimit x y (prod ρ v) m
  second : LawLimit x y (prod ρ w) m
  firstSquare : LawLimit x y (prod ρ (square v)) b
  secondSquare : LawLimit x y (prod ρ (square w)) b
  mixed : LawLimit x y (prod ρ (prod v w)) m

theorem linear_limit (hn : ∀ k i, 0 ≤ ρ k i) (h : Tested x y ρ m)
    (hv : Tested x y (prod ρ v) m) (hs : Tested x y (prod ρ (square v)) b) :
    LawLimit x y (prod ρ v) m := by
  apply hv.signed h hs
  · exact fun k i => add_nonneg (hn k i) (mul_nonneg (hn k i) (sq_nonneg _))
  intro k i
  simp only [prod,square]
  have he := mul_nonneg (hn k i)
    (show 0 ≤ v k i + (1 + v k i ^ 2) by nlinarith [sq_nonneg (v k i + 1/2)])
  linarith

theorem six_limits (hn : ∀ k i, 0 ≤ ρ k i) (h : Tested x y ρ m)
    (hv : Tested x y (prod ρ v) m) (hw : Tested x y (prod ρ w) m)
    (hs : Tested x y (prod ρ (square v)) b) (ht : Tested x y (prod ρ (square w)) b)
    (hu : Tested x y (prod ρ (prod v w)) m) :
    SixLimits x y ρ v w m b := by
  have h1 : ∀ k i, 0 ≤ prod ρ (square v) k i :=
    fun k i => mul_nonneg (hn k i) (sq_nonneg _)
  have h2 : ∀ k i, 0 ≤ prod ρ (square w) k i :=
    fun k i => mul_nonneg (hn k i) (sq_nonneg _)
  refine ⟨h.positive hn,linear_limit hn h hv hs,linear_limit hn h hw ht,
    hs.positive h1,ht.positive h2,hu.signed hs ht (fun k i => add_nonneg (h1 k i) (h2 k i)) ?_⟩
  intro k i
  simp only [prod,square,← mul_add]
  apply mul_nonneg (hn k i)
  nlinarith [sq_nonneg (v k i + w k i),sq_nonneg (v k i),sq_nonneg (w k i)]

end QuadraticTwists.Gaussian

namespace QuadraticTwists.Arithmetic.Joint.Intervals
open Finset Filter Topology Sieve TraceError ShortGaussian WalkTrace Gaussian Transfer MeasureTheory

variable (U : ℕ → Pair) (P : Finset ℕ) {a : ℝ}
    (E : PrimeEstimates) (H : SquareTrace.External) (F : Active.Fourier)
    (d : MixedInput.AdditiveDavenport)
    (hp : ∀ p ∈ P, Nat.Prime p) (ha : 0 < a) (ha' : a < 1/3)
    (hw : Tendsto (fun k => K (first (U k))) atTop atTop)
    (h₁ : ∀ k, (U k).D₁ = (U 0).D₁) (h₂ : ∀ k, (U k).D₂ = (U 0).D₂)
    (hf : ∀ k, forbidden (first (U k)) P = P) (hg : ∀ k, forbidden (second (U k)) P = P)
    (hω : ∀ k t, 0 < weight (U k).F t) (D : Ramanujan)
    (G : Cube P → ℝ) (hc : Continuous G) (hG : ∀ v, 0 ≤ G v) (M : MethodOfMoments)

include E H F d hp ha ha' hw h₁ h₂ hf hg hω D hc hG M

theorem mixed :
    Gaussian.Tested (n := fun k => (U k).F.d)
      (ShortGaussian.Z (Joint.left U) P (U 0).D₁) (ShortGaussian.Z (Joint.left U) P (U 0).D₂)
      (fun k t => density P hp D G (Joint.left U) k t *
        (value (Joint.left U) P a k t * value (Joint.right U) P a k t)) (localMass P G) := by
  refine ⟨?_,Cross.mixed_windows U P E H F d hp ha ha' hw h₁ h₂ hf hg hω D G hc M hG⟩
  intro S c
  rw [mul_comm (localMass P G)]
  simpa only [density,value,Joint.left,Joint.right,mon,localMass,mean,mul_assoc,WalkTrace.X,WalkTrace.W,powers,first,second]
    using Cross.mixed_polynomial U P E H F d hp ha ha' hw h₁ h₂ hf hg hω D G hc S c

/-- Arbitrary fixed real intervals on both axes, with no endpoint convention
or positive-mass condition. Continuous nonnegative local tests suffice. -/
theorem lemma_16_1 :
    SixLimits (n := fun k => (U k).F.d)
      (ShortGaussian.Z (Joint.left U) P (U 0).D₁) (ShortGaussian.Z (Joint.left U) P (U 0).D₂)
      (density P hp D G (Joint.left U)) (value (Joint.left U) P a) (value (Joint.right U) P a)
      (localMass P G) ((1+1/a)*localMass P G) := by
  have hs (I : Instance) (h : forbidden I P = P) : I.D.q.primeFactors ⊆ P := by
    rw [forbidden_eq] at h
    exact fun p hm => h ▸ mem_union_right P hm
  have hx : (U 0).D₁.q.primeFactors ⊆ P := hs _ (hf 0)
  have hy : (U 0).D₂.q.primeFactors ⊆ P := hs _ (hg 0)
  have hx' : ∀ k, sign (Joint.left U k).F (Joint.left U k).D = 1 := fun k => (U k).admissible₁
  have hy' : ∀ k, sign (Joint.right U k).F (Joint.right U k).D = 1 := fun k => (U k).admissible₂
  apply six_limits
  · exact fun k i => mul_nonneg (hω k i).le (hG _)
  · exact plain (Joint.left U) P (U 0) E d hp hw hx hy H hω D G hc hG M
  · exact linear (Joint.left U) P (U 0) E d hp hf hw ha ha' h₁ hx' hx hy H F hω D G hc hG M
  · exact linear (Joint.right U) P (U 0) E d hp hg hw ha ha' h₂ hy' hx hy H F hω D G hc hG M
  · exact squared (Joint.left U) P (U 0) E d hp hf hw ha ha' h₁ hx' hx hy H F hω D G hc hG M
  · exact squared (Joint.right U) P (U 0) E d hp hg hw ha ha' h₂ hy' hx hy H F hω D G hc hG M
  · exact mixed U P E H F d hp ha ha' hw h₁ h₂ hf hg hω D G hc hG M

end QuadraticTwists.Arithmetic.Joint.Intervals
