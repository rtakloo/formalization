import QuadraticTwists.VerticalLimit
import QuadraticTwists.CubeLaw
import QuadraticTwists.SingleDensity

/-! # The two full-family limits for continuous tests in Corollary 1.5 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Transfer
open Sieve TraceError Finset Filter Topology MeasureTheory

variable (J : ℕ → Instance) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (D : Ramanujan) (hh : SecondStart.Hecke) (H : Petersson.Inputs)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)

include hh H hw in
/-- With harmonic weights the limit is the product of the one-prime laws.
The total harmonic mass tends to one without any extra normalization. -/
theorem harmonic_vertical (hω : ∀ k i, 0 < weight (J k).F i)
    (μ : Measure (Set.Icc (-2:ℝ) 2)) [IsProbabilityMeasure μ]
    (ortho : ∀ m n : ℕ, (∫ x, Typical.U m x.val * Typical.U n x.val ∂μ) =
      if m = n then (1:ℝ) else 0)
    (G : Cube P → ℝ) (hG : Continuous G) :
    Tendsto (fun k => ∑ i, weight (J k).F i * G (coords P hp D (J k).F i))
      atTop (𝓝 (∫ z, G z * 1 ∂(Measure.pi fun _ : ↥P => μ))) := by
  refine continuous_trace J P hp D hh (Measure.pi fun _ : ↥P => μ)
    (fun _ => 1) continuous_const (fun k => weight (J k).F)
    (fun k i => (hω k i).le) ?_ G hG
  intro r hr
  simp only [mul_one,basis_integral μ ortho P hp hr]
  simpa only [trace,mean,eigen_one,one_mul] using fixed_trace J H hw 1 r one_pos hr.1

include hh H hw in
/-- With counting probability the limit has the product Euler density. -/
theorem ordinary_vertical (T : Inputs (fun k => (J k).F))
    (μ : Measure (Set.Icc (-2:ℝ) 2)) [IsProbabilityMeasure μ]
    (ortho : ∀ m n : ℕ, (∫ x, Typical.U m x.val * Typical.U n x.val ∂μ) =
      if m = n then (1:ℝ) else 0)
    (G : Cube P → ℝ) (hG : Continuous G) :
    Tendsto (fun k => ∑ i, (1 / ((J k).F.d : ℝ)) * G (coords P hp D (J k).F i))
      atTop (𝓝 (∫ z, G z * cubeDensity P z ∂(Measure.pi fun _ : ↥P => μ))) := by
  refine continuous_trace J P hp D hh (Measure.pi fun _ : ↥P => μ)
    (cubeDensity P) (density_continuous P hp) (fun k _ => 1 / ((J k).F.d : ℝ))
    (fun k _ => by positivity) ?_ G hG
  intro r hr
  rw [basis_density_integral μ ortho P hp hr]
  apply (vertical_trace J T H hw r hr.1).congr
  intro k
  rw [← Finset.mul_sum,one_div,div_eq_mul_inv,mul_comm]

end QuadraticTwists.Arithmetic.Transfer
