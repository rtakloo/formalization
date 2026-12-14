import QuadraticTwists.MovingResidual
import QuadraticTwists.IntervalTransfer

/-! # Separate localized linear and quadratic moments for §18 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Sieve Transfer TraceError PrimeMoment Finset Filter Topology Real Gaussian ShortGaussian MeasureTheory
open scoped Classical

variable (J : ℕ → Instance) (P : Finset ℕ) {a δ M : ℝ}

theorem localized_moments (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (hd : 0 ≤ δ) (hm : 0 < M) (ha : 0 < a) (ha' : a < (1-2*δ)/3)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (H : SquareTrace.External) (F : Active.Fourier) (hω : ∀ k t, 0 < weight (J k).F t)
    (D : Ramanujan) (G : Cube P → ℝ) (hg : Continuous G) (hG : ∀ v, 0 ≤ G v)
    (L : MethodOfMoments) (I : Set ℝ) (hi : I.OrdConnected) :
    let w := fun k t => weight (J k).F t * G (coords P hp D (J k).F t)
    let A := fun k => univ.filter fun t => (coord J P a).Z k t ∈ I
    let m := (∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)) * normalMass I
    Tendsto (fun k => ∑ t ∈ A k, w k t * (box (J k) P a).value t) atTop (𝓝 m) ∧
    Tendsto (fun k => ∑ t ∈ A k, w k t * padded J P δ a k t)
      atTop (𝓝 (ceilingTwo δ a * m)) := by
  intro w A m
  have ht (r : ℝ) := residual_intervals J P E hp hd hm ha ha' hw hq hs H F hω D G hg hG L r I hi
  let u := ∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)
  constructor
  · have hv := ((ht (-1)).sub (ht 1)).div_const 4
    rw [show (residualMean δ a (-1)*u*normalMass I - residualMean δ a 1*u*normalMass I)/4 = m by
      unfold residualMean m u; ring] at hv
    apply hv.congr
    intro k
    rw [← sum_sub_distrib,sum_div]
    exact sum_congr rfl fun _ _ => by unfold w residual; ring
  · have hv := (((ht (-1)).add (ht 1)).div_const 2).sub (ht 0)
    rw [show (residualMean δ a (-1)*u*normalMass I + residualMean δ a 1*u*normalMass I)/2 -
        residualMean δ a 0*u*normalMass I = ceilingTwo δ a * m by
      unfold residualMean m u; ring] at hv
    apply hv.congr
    intro k
    rw [← sum_add_distrib,sum_div,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by unfold w residual padded; ring

end QuadraticTwists.Arithmetic.Joint.LogTilt
