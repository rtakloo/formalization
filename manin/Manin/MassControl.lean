import Manin.ContactRate
import Mathlib.MeasureTheory.Measure.Real

/-! A coarse total-mass bound suffices for normalization, including
finiteness of the raw measure. -/
namespace Manin
open MeasureTheory Set

theorem finite_mass_of_error {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {q R : ℝ} (hq : 2 ≤ q) (hR : 0 ≤ R) (ht : 2 * R ≤ q)
    (hω : |μ.real univ - 1| ≤ R * q⁻¹) : IsFiniteMeasure μ ∧ μ univ ≠ 0 := by
  have hm := (contact_inverse_mass_bound (by linarith : 0 < q) hR ht hω).1
  have hp : 0 < μ.real univ := lt_of_lt_of_le (by norm_num) hm
  obtain ⟨h₁,h₂⟩ := ENNReal.toReal_pos_iff.mp hp
  exact ⟨⟨h₂⟩,h₁.ne'⟩

end Manin
