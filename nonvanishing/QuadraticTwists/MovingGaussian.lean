import QuadraticTwists.MovingWick
import QuadraticTwists.IntervalTransfer

/-! # One-dimensional short sums in §18 with a fixed local test -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Sieve Transfer TraceError PrimeMoment Finset Filter Topology Real Gaussian ShortGaussian MeasureTheory
open scoped Classical

variable (J : ℕ → Instance) (P : Finset ℕ) {a δ M : ℝ}

theorem short_coordinate (k : ℕ) (t : Fin (J k).F.d) :
    poly (shortSet J P a k) (movingRow J k) (J k).F t = (coord J P a).Z k t := by
  change _ = (∑ p ∈ shortSet J P a k, alpha (J k).D p * eigen (J k).F t p) / √(B (K (J k)))
  rw [poly,sum_div]
  exact sum_congr rfl fun p _ => by rw [movingRow,ShortGaussian.coeff,div_mul_eq_mul_div]

theorem short_intervals (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (hd : 0 ≤ δ) (hm : 0 < M) (ha : 0 < a) (ha' : a < 1/3)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
    (H : Petersson.Inputs) (hh : SecondStart.Hecke) (hω : ∀ k t, 0 < weight (J k).F t)
    (D : Ramanujan) (G : Cube P → ℝ) (hg : Continuous G) (hG : ∀ v, 0 ≤ G v)
    (L : MethodOfMoments) (I : Set ℝ) (hi : I.OrdConnected) :
    Tendsto (fun k => ∑ t ∈ univ.filter (fun t => (coord J P a).Z k t ∈ I),
      weight (J k).F t * G (coords P hp D (J k).F t)) atTop
      (𝓝 ((∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)) * normalMass I)) := by
  obtain ⟨y,hy⟩ := moving_rows J P E hp hd hm ha ha' hw hq
  let x := (coord J P a).Z
  let z := fun k => poly (shortSet J P a k) (y k) (J k).F
  let w := fun k t => weight (J k).F t * G (coords P hp D (J k).F t)
  let m := ∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)
  let f := fun k (t : Fin (J k).F.d) => ((J k).F.d:ℝ) * w k t
  let μ := fun k => uniform (J k).F
  have he (k : ℕ) (t : Fin (J k).F.d) : (μ k).w t * f k t = w k t := by
    have hn : (0:ℝ) < (J k).F.d := by exact_mod_cast (J k).F.positive
    simp only [μ,uniform,f,← mul_assoc,div_mul_cancel₀ _ hn.ne',one_mul]
  have hm' : Mixed μ x z f m := by
    intro i j
    have ht := continuous_wick H hh hw hy hω D hp i j G hg
    rw [mul_comm (wick i * wick j)] at ht
    apply ht.congr
    intro k
    simp only [Law.avg,mean,mon,← mul_assoc,he,w,monomial,short_coordinate,x,z]
  have hn : ∀ k t, 0 ≤ w k t := fun k t => mul_nonneg (hω k t).le (hG _)
  have hf : ∀ k t, 0 ≤ f k t := fun k t => mul_nonneg (Nat.cast_nonneg _) (hn k t)
  have ho : OpenLaw x z w m := by
    constructor
    · letI := satoTate_probability
      simpa only [mul_one] using harmonic_vertical J P hp D hh H hw hω satoTate satoTate_ortho G hg
    · intro R ξ hr
      simpa only [restricted,he] using hm'.positive L hf R ξ hr
  have h := ho.positive hn I Set.univ hi Set.ordConnected_univ
  unfold IntervalLimit Gaussian.inside Gaussian.window at h
  simpa [normal_univ,x,w,m] using h

end QuadraticTwists.Arithmetic.Joint.LogTilt
