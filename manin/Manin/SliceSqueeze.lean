import Mathlib.MeasureTheory.Function.L2Space

/-! Proposition 6.1, step 3. Cauchy–Schwarz and decay along finite
sets of places. Each second moment passes to the limit for fixed s. -/

namespace Manin
open MeasureTheory Set Filter Topology

/-- Cauchy–Schwarz against the constant function one, with the mass of
the finite measure left explicit. -/
theorem norm_integral_sq_le_mass {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] {F : X → ℂ}
    (hF : Integrable F ν) (h2 : Integrable (fun x => ‖F x‖ ^ 2) ν) :
    ‖∫ x, F x ∂ν‖ ^ 2 ≤ ν.real univ * ∫ x, ‖F x‖ ^ 2 ∂ν := by
  have hLp : MemLp F (ENNReal.ofReal 2) ν := by
    rw [ENNReal.ofReal_ofNat]
    exact (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mpr h2
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (memLp_const (1 : ℂ)) hLp
  simp only [norm_one, one_mul, Real.rpow_two, one_pow, integral_const, smul_eq_mul,
    mul_one, ← Real.sqrt_eq_rpow] at h
  have hs := pow_le_pow_left₀ (norm_nonneg _) ((norm_integral_le_integral_norm F).trans h) 2
  rwa [mul_pow, Real.sq_sqrt measureReal_nonneg,
    Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))] at hs

/-- A single sequence is represented using each admissible finite set.
The representation and second-moment limit may depend on the set. -/
theorem slice_squeeze {ι β X : Type*} [MeasurableSpace X]
    {ν : ι → Measure X} [∀ i, IsFiniteMeasure (ν i)] {l : Filter ι} {z : ι → ℂ}
    {A : Finset β → ℝ} {bad : Finset β} {C c : ℝ}
    (hc : Tendsto (fun i => (ν i).real univ) l (𝓝 c)) (hC : 0 ≤ C)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ s, Disjoint s bad ∧ A s < ε)
    (ht : ∀ s, Disjoint s bad → ∃ (F : X → ℂ) (b : ℝ),
      (∀ i, Integrable F (ν i)) ∧
      (∀ i, Integrable (fun x => ‖F x‖ ^ 2) (ν i)) ∧
      (∀ i, z i = ∫ x, F x ∂ν i) ∧
      Tendsto (fun i => ∫ x, ‖F x‖ ^ 2 ∂ν i) l (𝓝 b) ∧ b ≤ C * A s) :
    Tendsto z l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp : 0 < |c| * C + 1 := add_pos_of_nonneg_of_pos
    (mul_nonneg (abs_nonneg _) hC) zero_lt_one
  let δ := ε ^ 2 / (|c| * C + 1)
  have hδ : 0 < δ := div_pos (sq_pos_of_pos hε) hp
  obtain ⟨s, hs, hA⟩ := hsmall δ hδ
  obtain ⟨F, b, hF, h2, hz, hlim, hb⟩ := ht s hs
  have hb' : |c| * b < ε ^ 2 := by
    calc
      _ ≤ |c| * (C * A s) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ = |c| * C * A s := (mul_assoc _ _ _).symm
      _ ≤ |c| * C * δ := mul_le_mul_of_nonneg_left hA.le (mul_nonneg (abs_nonneg _) hC)
      _ < (|c| * C + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one _) hδ
      _ = ε ^ 2 := mul_div_cancel₀ _ hp.ne'
  filter_upwards [(hc.abs.mul hlim).eventually_lt_const hb'] with i hi
  rw [dist_zero_right, hz i]
  rw [abs_of_nonneg measureReal_nonneg] at hi
  exact lt_of_not_ge fun h => (not_lt_of_ge (pow_le_pow_left₀ hε.le h 2))
    ((norm_integral_sq_le_mass (hF i) (h2 i)).trans_lt hi)

end Manin
