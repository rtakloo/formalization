import Manin.IdealDivergence

/-! §6. Positive lower bounds just along the lattice box sequence
already suffice to contradict summability. -/
namespace Manin
open Filter Topology
open scoped NumberField nonZeroDivisors

theorem ideal_reciprocals_of_box {E : Type*} [Field E] [NumberField E]
    (h : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ Module.finrank ℚ E ≤
      ((normWindow (1 : (Ideal (𝓞 E))⁰) (C * (m : ℝ) ^ Module.finrank ℚ E)).card : ℝ)) :
    ¬ Summable (fun I : PrimeToIdeal (1 : (Ideal (𝓞 E))⁰) => (idealNorm I)⁻¹) := by
  intro hs
  obtain ⟨C,hC,hl⟩ := h
  let n := Module.finrank ℚ E
  have hn : 0 < n := Module.finrank_pos
  have ht : Tendsto (fun m : ℕ => C * (m : ℝ) ^ n) atTop atTop :=
    (tendsto_const_mul_pow_atTop hn.ne' hC).comp tendsto_natCast_atTop_atTop
  have hz := (ideal_density_zero_of_summable hs).comp ht
  have he : ∀ᶠ m : ℕ in atTop, 1 / C ≤ ((normWindow (1 : (Ideal (𝓞 E))⁰)
      (C * (m : ℝ) ^ n)).card : ℝ) / (C * (m : ℝ) ^ n) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hpos : 0 < (m : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hm) _
    rw [← mul_div_mul_right (1 : ℝ) C hpos.ne',one_mul]
    exact div_le_div_of_nonneg_right (hl m hm) (mul_pos hC hpos).le
  exact not_le.mpr (one_div_pos.mpr hC) (le_of_tendsto_of_tendsto tendsto_const_nhds hz he)

end Manin
