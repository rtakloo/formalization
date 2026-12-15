import QuadraticTwists.VarySquareLaw
import QuadraticTwists.VarySquarePair
import QuadraticTwists.VaryProjectionWalk

/-! # Trimmed version of Lemma 16.1 for Theorem 20.3, reduced to the mixed local tests. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.VarySquare
open Sieve Real Filter Topology Finset TraceError PrimeMoment ShortGaussian Gaussian VaryRows
open Intervals VaryProjection.Trimmed Transfer

variable (U : ℕ → Pair) (P : Finset ℕ) {a : ℝ}

def MixedTests (T : ℕ → Finset ℕ) (x y : ℕ → ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ i j s : ℕ, LocalIndex P s → Tendsto (fun k =>
    mean (U k).F (fun t => eigen (U k).F t s *
      ((box (first (U k)) P a).value t * (box (second (U k)) P a).value t *
        monomial (Joint.left U) T x y i j k t))) atTop
        (𝓝 (if s = 1 then wick i*wick j else 0))

theorem six_of_mixed (E : PrimeEstimates) (H : SquareTrace.External) (F : Active.Fourier)
    (hp : ∀ p ∈ P, Nat.Prime p) (ha : 0 < a) (ha' : a < 1/3)
    (hw : Tendsto (fun k => K (first (U k))) atTop atTop)
    (hi : Tendsto (fun k => log ((U k).D₁.q:ℝ) / log (K (first (U k)))) atTop (𝓝 0))
    (hj : Tendsto (fun k => log ((U k).D₂.q:ℝ) / log (K (first (U k)))) atTop (𝓝 0))
    (hr : PrimeMoment.WickRows (Joint.left U) P (fun k => trim (U k) P)
      (fun k => ShortGaussian.coeff (U k).D₁ (K (first (U k))))
      (fun k => ShortGaussian.coeff (U k).D₂ (K (first (U k)))))
    (hm : MixedTests U P (fun k => trim (U k) P)
      (fun k => ShortGaussian.coeff (U k).D₁ (K (first (U k))))
      (fun k => ShortGaussian.coeff (U k).D₂ (K (first (U k)))) a)
    (hω : ∀ k t, 0 < weight (U k).F t)
    (D : Ramanujan) (G : Cube P → ℝ) (hg : Continuous G)
    (hG : ∀ z, 0 ≤ G z) (M : MethodOfMoments) :
    SixLimits (n := fun k => (U k).F.d)
      (z (Joint.left U) U P (fun k => (U k).D₁)) (z (Joint.left U) U P (fun k => (U k).D₂))
      (Intervals.density P hp D G (Joint.left U)) (value (Joint.left U) P a)
      (value (Joint.right U) P a) (localMass P G) ((1+1/a)*localMass P G) := by
  obtain ⟨⟨hv,hs⟩,hw',ht⟩ := pair_tests U P E H F hp ha ha' hw hi hj hr
  apply six_basis (Joint.left U) P _ _ H.first.petersson H.hecke hw hp hω D G hg hG M (b := 1+1/a)
  · intro i j s h
    simp only [one_mul]
    exact local_wick H.first.petersson H.hecke hw hr i j s h
  · intro i j s h
    simp only [one_mul]
    exact hv i j s h
  · intro i j s h
    simp only [one_mul]
    exact hw' i j s h
  · exact hs
  · exact ht
  · intro i j s h
    simp only [one_mul]
    exact hm i j s h

end QuadraticTwists.Arithmetic.Joint.VarySquare
