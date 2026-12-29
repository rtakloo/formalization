import HilbertRealWW

/-! §25 WW09. Complete the square and spend four powers of the
denominator on absolute convergence. Here r=√b. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Complex

def denom (r x y : ℝ) := line y * line x + (r:ℂ)^2

def density (a c y : ℝ) := a * (1+(a*(y+c))^2)⁻¹

theorem complete_square (r x y : ℝ) :
    let A := 1+x^2
    let B := A+r^2
    ‖denom r x y‖^2 = B^2/A * (1+((A/B)*(y + -(r^2*x/A)))^2) := by
  intro A B
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by unfold B; positivity
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [denom,line,pow_two]
  field_simp
  unfold B A
  ring

theorem fourth_power {r D A B z : ℝ} (hr : 0 < r) (hd : 0 ≤ D)
    (ha : 0 < A) (hb : B = A+r^2) (eq : D^2 = B^2/A * (1+z^2))
    {k : ℕ} (hk : 4 ≤ k) :
    0 < D ∧ r^k / D^k ≤ r^4/B^2 * (A/B * (1+z^2)⁻¹) := by
  have hp : 0 < B := by rw [hb]; positivity
  have hab : A ≤ B := by rw [hb]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hq : B ≤ D^2 := by
    rw [eq]
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (by nlinarith))
    rw [le_div_iff₀ ha,sq]
    exact mul_le_mul_of_nonneg_left hab hp.le
  have h : r ≤ D := by nlinarith
  have hd' := hr.trans_le h
  refine ⟨hd',?_⟩
  rw [← div_pow]
  refine (pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀ h hd) hk).trans ?_
  rw [div_pow,show D^4 = (D^2)^2 by ring,eq]
  have hz : 0 < 1+z^2 := by positivity
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have H : A ≤ B*(1+z^2) := hab.trans (le_mul_of_one_le_right hp.le (by nlinarith))
  linear_combination r^4*A*B^3*(1+z^2)*H

theorem denom_bound {r : ℝ} (hr : 0 < r) (x y : ℝ) {k : ℕ} (hk : 4 ≤ k) :
    let A := 1+x^2
    let B := A+r^2
    0 < ‖denom r x y‖ ∧ r^k / ‖denom r x y‖^k ≤
      r^4/B^2 * density (A/B) (-(r^2*x/A)) y :=
  fourth_power hr (norm_nonneg _) (by positivity : 0 < 1+x^2) rfl (complete_square r x y) hk

end QuadraticTwists.Hilbert.Hecke
