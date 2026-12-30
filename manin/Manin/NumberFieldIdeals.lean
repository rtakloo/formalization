import Manin.NormWindows
import Manin.IdealCharacters

/-! Lemma 3.3, Step 1, in degree at least two. Keep the ray class
label and the fixed-field, fixed-modulus bound of Gun, Ramaré and
Sivaraman, Theorem 1, explicit. The indices are actual integral ideals. -/

namespace Manin

open Filter Topology MeasureTheory
open scoped NumberField nonZeroDivisors

variable {K H : Type*} [Field K] [NumberField K] [Fintype H] [DecidableEq H]
    {q : (Ideal (𝓞 K))⁰} {c : PrimeToIdeal q → H} {α : ℝ}

noncomputable def rayResidue (q : (Ideal (𝓞 K))⁰) (α : ℝ) : ℝ :=
  α * (Nat.card (𝓞 K ⧸ q.val)ˣ : ℝ) / Ideal.absNorm q.val

/-- The estimate used from [37, Theorem 1]. The two nonnegative constants
may depend on K and the modulus. Here α is the residue of the ordinary
Dedekind zeta function before omitting finite Euler factors. Identification of c with the narrow class map is required. -/
def RayClassEstimate (q : (Ideal (𝓞 K))⁰) (c : PrimeToIdeal q → H) (α : ℝ) : Prop :=
  ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ j, ∀ X : ℝ, 1 ≤ X →
    |(((normWindow q X).filter fun I => c I = j).card : ℝ) -
      α * (Nat.card (𝓞 K ⧸ q.val)ˣ : ℝ) / Fintype.card H * (X / Ideal.absNorm q.val)| ≤
      C * (X / (Ideal.absNorm q.val : ℝ)) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) + D

theorem rayClassCount_of_estimate (hn : 2 ≤ Module.finrank ℚ K) (he : RayClassEstimate q c α) :
    RayClassCount (normWindow q) c (rayResidue q α) := by
  obtain ⟨C,D,hC,hD,h⟩ := he
  have hn' : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast (by omega : 1 ≤ Module.finrank ℚ K)
  have hd : 0 < (Module.finrank ℚ K : ℝ)⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hn')
  have hp : 0 ≤ 1 - (Module.finrank ℚ K : ℝ)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ hn')
  have hq : (1 : ℝ) ≤ Ideal.absNorm q.val := by
    have hz : q.val ≠ ⊥ := nonZeroDivisors.ne_zero q.property
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hz))
  apply rayClassCount_of_power_saving hd
  intro j
  refine ⟨C + D, fun X hX => ?_⟩
  have hx := zero_le_one.trans hX
  have hbound := Real.rpow_le_rpow (div_nonneg hx (zero_le_one.trans hq))
    (div_le_self hx hq) hp
  rw [rayResidue, show α * (Nat.card (𝓞 K ⧸ q.val)ˣ : ℝ) / Ideal.absNorm q.val /
    Fintype.card H * X = α * (Nat.card (𝓞 K ⧸ q.val)ˣ : ℝ) / Fintype.card H *
      (X / Ideal.absNorm q.val) by ring, add_mul]
  exact (h j X hX).trans (add_le_add (mul_le_mul_of_nonneg_left hbound hC)
    (le_mul_of_one_le_right hD (Real.one_le_rpow hX hp)))

theorem tendsto_numberField_series [CommGroup H] (hn : 2 ≤ Module.finrank ℚ K)
    (he : RayClassEstimate q c α) (χ : H →* ℂ) [Decidable (χ = 1)]
    {ψ : ℝ → ℂ} (hc : Continuous ψ) (hk : HasCompactSupport ψ) :
    (∀ t : ℝ, Summable fun I : PrimeToIdeal q =>
      χ (c I) / (idealNorm I : ℂ) * ψ (Real.log (idealNorm I) - t)) ∧
    Tendsto (fun t : ℝ => ∑' I : PrimeToIdeal q,
      χ (c I) / (idealNorm I : ℂ) * ψ (Real.log (idealNorm I) - t))
      atTop (𝓝 ((if χ = 1 then (rayResidue q α : ℂ) else 0) * ∫ x, ψ x)) := by
  classical
  exact tendsto_ray_class_series one_le_idealNorm (mem_normWindow q)
    (rayClassCount_of_estimate hn he) χ hc hk

end Manin
