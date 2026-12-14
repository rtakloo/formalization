import QuadraticTwists.IntervalTransfer

/-! # Polynomial and interval limits for the individual insertions in Lemma 16.1 -/
noncomputable section
namespace QuadraticTwists.Gaussian
open Finset Filter Topology

variable {n : ℕ → ℕ} {x y f g : Vector n} {m s : ℝ}

/-- The two conclusions of Lemma 16.1. Each f includes the harmonic weight,
the local test and the insertion. A polynomial is its finite coefficient table. -/
structure LawLimit (x y f : Vector n) (m : ℝ) : Prop where
  polynomial : ∀ (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ),
    Tendsto (fun k => ∑ t, f k t * ∑ r ∈ S, c r * mon x y r.1 r.2 k t)
      atTop (𝓝 (m * ∑ r ∈ S, c r * (wick r.1 * wick r.2)))
  intervals : AllIntervals x y f m

structure Tested (x y f : Vector n) (m : ℝ) : Prop where
  polynomial : ∀ (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ),
    Tendsto (fun k => ∑ t, f k t * ∑ r ∈ S, c r * mon x y r.1 r.2 k t)
      atTop (𝓝 (m * ∑ r ∈ S, c r * (wick r.1 * wick r.2)))
  boxes : ∀ I ξ, Valid I ξ → Tendsto (fun k => ∑ i ∈ region x y I ξ k, f k i)
    atTop (𝓝 (m * limitMass I ξ))

theorem Tested.openLaw (h : Tested x y f m) : OpenLaw x y f m := by
  refine ⟨?_,h.boxes⟩
  simpa [mon,wick] using h.polynomial {(0,0)} (fun _ => 1)

theorem Tested.positive (h : Tested x y f m) (hf : ∀ k i, 0 ≤ f k i) :
    LawLimit x y f m := ⟨h.polynomial,h.openLaw.positive hf⟩

theorem Tested.signed {v : Vector n} {c : ℝ} (h : Tested x y f m)
    (hg : Tested x y g s) (hv : Tested x y v c)
    (hn : ∀ k i, 0 ≤ g k i + v k i) (ht : ∀ k i, 0 ≤ f k i + (g k i + v k i)) :
    LawLimit x y f m :=
  ⟨h.polynomial,h.openLaw.signed (hg.openLaw.add hv.openLaw) hn ht⟩

end QuadraticTwists.Gaussian

namespace QuadraticTwists.Arithmetic.Joint.Intervals
open Finset Filter Topology Sieve TraceError ShortGaussian Gaussian Transfer MeasureTheory

def density (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (D : Ramanujan)
    (G : Cube P → ℝ) (J : ℕ → Instance) (k : ℕ) (t : Fin (J k).F.d) :=
  weight (J k).F t * G (coords P hp D (J k).F t)

def localMass (P : Finset ℕ) (G : Cube P → ℝ) :=
  ∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)

def value (J : ℕ → Instance) (P : Finset ℕ) (a : ℝ) (k : ℕ) :=
  (box (J k) P a).value

variable (J : ℕ → Instance) (P : Finset ℕ) (R : Pair) {a : ℝ}
    (E : PrimeEstimates) (d : MixedInput.AdditiveDavenport)
    (hp : ∀ p ∈ P, Nat.Prime p) (hP : ∀ k, forbidden (J k) P = P)
    (hw : Tendsto (fun k => K (J k)) atTop atTop) (ha : 0 < a) (ha' : a < 1/3)
    (hd : ∀ k, (J k).D = (J 0).D) (hsig : ∀ k, sign (J k).F (J k).D = 1)
    (h₁ : R.D₁.q.primeFactors ⊆ P) (h₂ : R.D₂.q.primeFactors ⊆ P)
    (H : SquareTrace.External) (F : Active.Fourier)
    (hω : ∀ k t, 0 < weight (J k).F t) (D : Ramanujan)
    (G : Cube P → ℝ) (hg : Continuous G) (hG : ∀ v, 0 ≤ G v) (M : MethodOfMoments)

include E d hp hw h₁ h₂ H hω D hg hG M

theorem plain :
    Gaussian.Tested (n := fun k => (J k).F.d) (ShortGaussian.Z J P R.D₁) (ShortGaussian.Z J P R.D₂) (density P hp D G J) (localMass P G) := by
  refine ⟨?_,ShortGaussian.rectangles J R P E d H.first.petersson H.hecke hw hp h₁ h₂ hω D G hg M hG⟩
  intro S c
  rw [mul_comm (localMass P G)]
  simpa only [density,mon,localMass,mean,mul_assoc] using
    ShortGaussian.polynomial J R P E d H.first.petersson H.hecke hw hp h₁ h₂ hω D G hg S c

include hP ha ha' hd hsig F

theorem linear :
    Gaussian.Tested (n := fun k => (J k).F.d) (ShortGaussian.Z J P R.D₁) (ShortGaussian.Z J P R.D₂) (fun k t => density P hp D G J k t * value J P a k t)
      (localMass P G) := by
  refine ⟨?_,Offset.signed_windows J P R E d hp hP hw ha ha' hd hsig h₁ h₂ H F hω D G hg M hG⟩
  intro S c
  rw [mul_comm (localMass P G)]
  simpa only [density,value,mon,localMass,mean,mul_assoc] using
    LinearGaussian.linear_polynomial J P R E d hp hP hw ha ha' hd hsig h₁ h₂ H F hω D G hg S c

theorem squared :
    Gaussian.Tested (n := fun k => (J k).F.d) (ShortGaussian.Z J P R.D₁) (ShortGaussian.Z J P R.D₂) (fun k t => density P hp D G J k t * value J P a k t ^ 2)
      ((1+1/a)*localMass P G) := by
  refine ⟨?_,Offset.square_windows J P R E d hp hP hw ha ha' hd hsig h₁ h₂ H F hω D G hg M hG⟩
  intro S c
  rw [mul_right_comm (1+1/a)]
  simpa only [density,value,mon,localMass,mean,mul_assoc] using
    Offset.square_polynomial J P R E d hp hP hw ha ha' hd hsig h₁ h₂ H F hω D G hg S c

end QuadraticTwists.Arithmetic.Joint.Intervals
