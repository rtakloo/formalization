import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.MeasureTheory.Group.Measure

/-! §6. The normal coordinates of order one form exactly p times
the p-adic units. -/

namespace Manin
open MeasureTheory Set

noncomputable def padicOrderOne (p : ℕ) [Fact p.Prime] : Set ℤ_[p] :=
  {x | PadicInt.toZMod x = 0 ∧ PadicInt.toZModPow 2 x ≠ 0}

variable {p : ℕ} [Fact p.Prime]

theorem padic_zero_iff_dvd (x : ℤ_[p]) : PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

theorem padicOrderOne_iff (x : ℤ_[p]) :
    x ∈ padicOrderOne p ↔ (p : ℤ_[p]) ∣ x ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ x := by
  change (PadicInt.toZMod x = 0 ∧ PadicInt.toZModPow 2 x ≠ 0) ↔ _
  rw [padic_zero_iff_dvd, ne_eq, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton]

theorem padicOrderOne_preimage (p : ℕ) [Fact p.Prime] :
    (fun w : ℤ_[p] => (p : ℤ_[p]) * w) ⁻¹' padicOrderOne p =
      {w | PadicInt.toZMod w ≠ 0} := by
  ext w
  change (p : ℤ_[p]) * w ∈ padicOrderOne p ↔ PadicInt.toZMod w ≠ 0
  rw [padicOrderOne_iff, and_iff_right (dvd_mul_right _ _), pow_two,
    mul_dvd_mul_iff_left (PadicInt.prime_p (p := p)).ne_zero, ne_eq, padic_zero_iff_dvd]

theorem padicOrderOne_image (p : ℕ) [Fact p.Prime] :
    (fun w : ℤ_[p] => (p : ℤ_[p]) * w) '' {w | PadicInt.toZMod w ≠ 0} = padicOrderOne p := by
  rw [← padicOrderOne_preimage p]
  apply Set.image_preimage_eq_of_subset
  intro x hx
  obtain ⟨w, hw⟩ := (padic_zero_iff_dvd x).mp hx.1
  exact ⟨w, hw.symm⟩

theorem padicOrderOne_measurable (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [OpensMeasurableSpace ℤ_[p]] :
    MeasurableSet (padicOrderOne p) := by
  have hm (n : ℕ) : MeasurableSet {x : ℤ_[p] | (p : ℤ_[p]) ^ n ∣ x} := by
    have he : {x : ℤ_[p] | (p : ℤ_[p]) ^ n ∣ x} =
        {x : ℤ_[p] | ‖x‖ ≤ (p : ℝ) ^ (-(n : ℤ))} := by
      ext x
      simp only [mem_setOf_eq, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
    rw [he]
    exact (isClosed_le continuous_norm continuous_const).measurableSet
  have he : padicOrderOne p =
      {x : ℤ_[p] | (p : ℤ_[p]) ^ 1 ∣ x} ∩ {x : ℤ_[p] | (p : ℤ_[p]) ^ 2 ∣ x}ᶜ := by
    ext x
    simp only [padicOrderOne_iff, mem_setOf_eq, mem_inter_iff, mem_compl_iff, pow_one]
  rw [he]
  exact (hm 1).inter (hm 2).compl

theorem padicOrderOne_restrict [MeasurableSpace ℤ_[p]] (σ : Measure ℤ_[p]) :
    (σ.restrict {x | PadicInt.toZMod x = 0}).restrict (padicOrderOne p) =
      σ.restrict (padicOrderOne p) :=
  Measure.restrict_restrict_of_subset fun _ hx => hx.1

end Manin
