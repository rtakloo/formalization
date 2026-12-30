import Manin.ShellCharacter
import Manin.CentralMean
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Lemma 6.3. At a good reduction point, use the uniform normal
residue for a simple pole. For a higher pole translate the last digit
within each normal residue cell. -/
namespace Manin
open MeasureTheory Set

variable {D k : Type*} [MeasurableSpace D] {μ : Measure D} [IsFiniteMeasure μ]
    [Field k] [Fintype k] [DecidableEq k] {T : Set D} {F : D → ℂ}
    {w : D → kˣ} {a : k} {ψ : AddChar k ℂ}

omit [IsFiniteMeasure μ] in
theorem integral_shell_cells (hm : ∀ b, MeasurableSet {x ∈ T | w x = b})
    (hi : IntegrableOn F T μ) :
    (∫ x in T, F x ∂μ) = ∑ b : kˣ, ∫ x in {x ∈ T | w x = b}, F x ∂μ := by
  have he : (⋃ b : kˣ, {x ∈ T | w x = b}) = T := by ext; simp
  have hd : Pairwise (fun b c : kˣ => Disjoint {x ∈ T | w x = b} {x ∈ T | w x = c}) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ hb hc => h (hb.2.symm.trans hc.2)
  simpa only [he] using integral_fintype_iUnion hm hd
    (fun _ => hi.mono_set (fun _ hx => hx.1))

omit [IsFiniteMeasure μ] in
theorem norm_integral_shell_simple (hm : ∀ b, MeasurableSet {x ∈ T | w x = b})
    (hw : ∀ b, μ.real {x ∈ T | w x = b} = μ.real T / Fintype.card kˣ)
    (hi : IntegrableOn F T μ) (hψ : ψ ≠ 0) (ha : a ≠ 0)
    (hf : ∀ x ∈ T, F x = ψ (a * (w x : k)⁻¹)) :
    ‖∫ x in T, F x ∂μ‖ = (1 / ((Fintype.card k : ℝ) - 1)) * μ.real T := by
  have he (b : kˣ) : (∫ x in {x ∈ T | w x = b}, F x ∂μ) =
      (μ.real T / Fintype.card kˣ) • ψ (a * (b : k)⁻¹) := by
    have ht : EqOn F (fun _ => ψ (a * (b : k)⁻¹)) {x ∈ T | w x = b} := by
      intro x hx
      rw [hf x hx.1,hx.2]
    rw [setIntegral_congr_fun (hm b) ht,setIntegral_const,hw]
  rw [integral_shell_cells hm hi,Finset.sum_congr rfl (fun b _ => he b),← Finset.smul_sum,
    sum_shell_inverse hψ ha,norm_smul,Real.norm_of_nonneg
      (div_nonneg measureReal_nonneg (Nat.cast_nonneg _)),norm_neg,norm_one,mul_one,
      Fintype.card_units,Nat.cast_sub Fintype.card_pos,Nat.cast_one,one_div,mul_comm,div_eq_mul_inv]

omit [IsFiniteMeasure μ] in
theorem integral_shell_higher (hm : ∀ b, MeasurableSet {x ∈ T | w x = b})
    (hi : IntegrableOn F T μ)
    (hs : ∀ b : kˣ, ∃ (s : D → D) (c : ℂ), c ≠ 1 ∧
      MeasurePreserving s (μ.restrict {x ∈ T | w x = b}) (μ.restrict {x ∈ T | w x = b}) ∧
      ∀ x ∈ T, w x = b → F (s x) = c * F x) :
    (∫ x in T, F x ∂μ) = 0 := by
  rw [integral_shell_cells hm hi]
  refine Finset.sum_eq_zero (fun b _ => ?_)
  obtain ⟨s,c,hc,hmp,hf⟩ := hs b
  let ν := μ.restrict {x ∈ T | w x = b}
  have hfi : Integrable F ν := hi.mono_set (fun _ hx => hx.1)
  have he : (∫ x, F x ∂ν) = c * ∫ x, F x ∂ν := by
    have hfm : AEStronglyMeasurable F (ν.map s) := hmp.map_eq.symm ▸ hfi.aestronglyMeasurable
    rw [← integral_const_mul]
    calc
      _ = ∫ x, F (s x) ∂ν := by rw [← integral_map hmp.measurable.aemeasurable hfm,hmp.map_eq]
      _ = _ := integral_congr_ae ((ae_restrict_mem (hm b)).mono fun x hx => hf x hx.1 hx.2)
  exact (mul_eq_zero.mp (show (c - 1) * (∫ x, F x ∂ν) = 0 by
    rw [sub_mul,one_mul,← he,sub_self])).resolve_left (sub_ne_zero.mpr hc)

end Manin
