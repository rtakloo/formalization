import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Real.Sqrt

/-! §6. The smooth point and exceptional point estimates give simultaneous
uniform constants and residue field thresholds for the shell bounds. -/

namespace Manin
open Asymptotics Filter

theorem nil_shell_sizes {ι : Type*} {p N E : ι → ℝ} {d : ℕ} (m : ℕ)
    (hp : Tendsto p cofinite atTop)
    (hn : (fun v => N v - p v ^ (d - 1)) =O[cofinite]
      (fun v => p v ^ (d - 1) * Real.sqrt (p v)⁻¹))
    (he : E =O[cofinite] (fun v => p v ^ (d - 1) / p v)) :
    ∃ A C : ℝ, 0 ≤ C ∧ ∀ᶠ v in cofinite, 2 ≤ p v ∧ 4 * (2*C + 2*m) ≤ p v ∧
      0 < p v ^ (d - 1) ∧ (2*A)^2 ≤ p v ∧
      |N v - p v ^ (d - 1)| ≤ A * p v ^ (d - 1) * Real.sqrt (p v)⁻¹ ∧
      E v ≤ C * p v ^ (d - 1) / p v := by
  obtain ⟨A, _, hA⟩ := hn.exists_nonneg
  obtain ⟨C, hC, hE⟩ := he.exists_nonneg
  refine ⟨A, C, hC, ?_⟩
  filter_upwards [hp.eventually_ge_atTop 2, hp.eventually_ge_atTop (4 * (2*C + 2*m)),
    hp.eventually_ge_atTop ((2*A)^2), hA.bound, hE.bound] with v hv hlarge ha hN hb
  have hpos : 0 < p v := lt_of_lt_of_le zero_lt_two hv
  have hpow := pow_pos hpos (d - 1)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hpow.le (Real.sqrt_nonneg _)),
    ← mul_assoc] at hN
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (div_nonneg hpow.le hpos.le),
    ← mul_div_assoc] at hb
  exact ⟨hv, hlarge, hpow, ha, hN, (le_abs_self _).trans hb⟩

end Manin
