import QuadraticTwists.Transform
import QuadraticTwists.Dyadic
import QuadraticTwists.BoxAbsolute

/-! # The second trace, up to the nonzero frequencies in §5 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.SquareTrace
open Real Finset Filter Topology Sieve TraceError Transform DoublePoisson

/-- Classical inputs. No stationary phase or mean estimate occurs here. -/
structure External : Prop where
  first : FirstMoment.External
  hecke : SecondStart.Hecke
  bessel : Complement.DLMF
  poisson : DoublePoisson.Formula
  progression : EulerZero.EulerMaclaurin
  mellin : DiagonalMellin.Inputs

variable (J : Instance)

def moment (r : ℕ) :=
  ∑ i, (weight J.F i : ℂ) * eigen J.F i r * J.X.central i ^ 2

def main (r : ℕ) :=
  4 * (cq J.D:ℂ) * J.D.value r * tau r / (√(r:ℝ):ℂ) * (Cq J - log r / 2 : ℝ)

/-- Explicit nonzero Fourier expression, including the exterior factors. -/
def nonzero := oscillation Dyadic.partition J

theorem real_error (H : FirstMoment.External) (hs : sign J.F J.D = 1) (r : ℕ) :
    moment J r - main J r = (squareError J r:ℂ) := by
  unfold moment main squareError mean squareMain
  push_cast
  simp_rw [FirstMoment.center_real H J hs,← FirstMoment.chi_real J.D]
  simp only [mul_assoc]

theorem equality (H : External) (hk : 6 ≤ K J) (hs : sign J.F J.D = 1)
    (r : ℕ) (hr : 0 < r) :
    moment J r = main J r + nonzero J r + (Diagonal.error J r:ℂ) := by
  have he := exact_split Dyadic.partition J H.poisson H.first H.hecke H.bessel hk hs r hr
  rw [← real_error J H.first hs] at he
  unfold nonzero
  linear_combination he

/-- Both constants are chosen before the weight, conductor and insertion.
The length restriction here concerns r alone. -/
theorem uniform {η A : ℝ} (hη : 0 < η) (hA : 0 < A) (H : External) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → sign J.F J.D = 1 →
      ∀ r : ℕ, 0 < r → (r:ℝ) ≤ K J ^ (1-η) →
      ‖moment J r - main J r - nonzero J r‖ ≤ C * K J ^ (-A) := by
  obtain ⟨C,K₁,hC,h⟩ := Diagonal.uniform hη hA H.first.contour H.progression H.mellin
  refine ⟨C,max 6 K₁,hC,?_⟩
  intro J hj hs r hr ht
  rw [equality J H (le_of_max_le_left hj) hs r hr,add_assoc,add_sub_cancel_left,
    add_sub_cancel_left, Complex.norm_real,Real.norm_eq_abs]
  exact h J (le_of_max_le_right hj) r ht

end QuadraticTwists.Arithmetic.SquareTrace
