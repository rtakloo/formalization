import QuadraticTwists.TraceForms

/-! # Quadratic identity for arbitrary transformed coefficients in §10 -/
noncomputable section
namespace QuadraticTwists.Squarefree
open Real Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def energy (p : ι → ℝ) (w : Divisor ι → ℝ) :=
  ∑ d, weight p d * w d * w d

def logEnergy (p : ι → ℝ) (w : Divisor ι → ℝ) :=
  ∑ j, log (p j) * form (fun i => if i = j then logBlock (p i)
    else diag (mass (p i))) w w

theorem profile_quadratic (p : ι → ℝ) (hp : ∀ i, 1 < p i) (w : Divisor ι → ℝ) (C : ℝ) :
    (∑ m, ∑ l, coeff p w m * coeff p w l * kernel p C m l) =
      C * energy p w - logEnergy p w := by
  have h : ∀ j, form (fun i => if i = j then logBlock (p i)
        else diag (mass (p i))) w w =
      form (fun i => if i = j then D (p i) else A (p i)) (coeff p w) (coeff p w) :=
    fun j => (logarithmic p hp w w j).symm
  unfold energy logEnergy
  simp_rw [h,← ordinary p hp w w]
  unfold form kernel
  simp_rw [mul_sub,Finset.mul_sum,Finset.sum_sub_distrib]
  congr 1
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [sum_comm (s := (univ : Finset ι))]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm (s := (univ : Finset ι))]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end QuadraticTwists.Squarefree
