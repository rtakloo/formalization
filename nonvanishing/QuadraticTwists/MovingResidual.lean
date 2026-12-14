import QuadraticTwists.MovingTangent
import QuadraticTwists.IntervalTransfer

/-! # Localized positive quadratic test for §18 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Sieve Transfer TraceError PrimeMoment Finset Filter Topology Real Gaussian ShortGaussian MeasureTheory
open scoped Classical

variable (J : ℕ → Instance) (P : Finset ℕ) {a δ M : ℝ}

theorem residual_intervals (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (hd : 0 ≤ δ) (hm : 0 < M) (ha : 0 < a) (ha' : a < (1-2*δ)/3)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (H : SquareTrace.External) (F : Active.Fourier) (hω : ∀ k t, 0 < weight (J k).F t)
    (D : Ramanujan) (G : Cube P → ℝ) (hg : Continuous G) (hG : ∀ v, 0 ≤ G v)
    (L : MethodOfMoments) (r : ℝ) (I : Set ℝ) (hi : I.OrdConnected) :
    Tendsto (fun k => ∑ t ∈ univ.filter (fun t => (coord J P a).Z k t ∈ I),
      weight (J k).F t * G (coords P hp D (J k).F t) * residual J P δ a r k t) atTop
      (𝓝 (residualMean δ a r * (∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)) * normalMass I)) := by
  obtain ⟨y,hy,hr⟩ := balanced_rows J P E hp hd hm ha (by linarith) hw hq
  let x := (coord J P a).Z
  let z := fun k => poly (shortSet J P a k) (y k) (J k).F
  let w := fun k t => weight (J k).F t * G (coords P hp D (J k).F t) * residual J P δ a r k t
  let m := residualMean δ a r * (∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate))
  let f := fun k (t : Fin (J k).F.d) => ((J k).F.d:ℝ) * w k t
  let μ := fun k => uniform (J k).F
  have he (k : ℕ) (t : Fin (J k).F.d) : (μ k).w t * f k t = w k t := by
    have hn : (0:ℝ) < (J k).F.d := by exact_mod_cast (J k).F.positive
    simp only [μ,uniform,f,← mul_assoc,div_mul_cancel₀ _ hn.ne',one_mul]
  have hm' : Mixed μ x z f m := by
    intro i j
    have ht := residual_mixed J P E hp hd hm hw hq ha ha' hs H F hy hr hω D G hg r i j
    apply ht.congr
    intro k
    simp only [Law.avg,mean,mon,← mul_assoc,he,w,monomial,short_coordinate,x,z]
  have hn : ∀ k t, 0 ≤ w k t := fun k t => mul_nonneg (mul_nonneg (hω k t).le (hG _))
    (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (le_max_right _ _)))
  have hf : ∀ k t, 0 ≤ f k t := fun k t => mul_nonneg (Nat.cast_nonneg _) (hn k t)
  have ho : OpenLaw x z w m := by
    constructor
    · simpa only [Law.avg,he] using hm'.total
    · intro R ξ hr
      simpa only [restricted,he] using hm'.positive L hf R ξ hr
  have h := ho.positive hn I Set.univ hi Set.ordConnected_univ
  unfold IntervalLimit Gaussian.inside Gaussian.window at h
  simpa [normal_univ,x,w,m] using h

end QuadraticTwists.Arithmetic.Joint.LogTilt
