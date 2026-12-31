import Manin.TorusLogMeasure
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.MeasureTheory.Measure.Prod

/-! Lemma 7.1. Compare the masses of the norm-one quotient via
the logarithm marginal of each disintegration. Choices of section
need not agree. -/
namespace Manin
open MeasureTheory Set NumberField
open scoped ENNReal

variable {A C : Type*} [MeasurableSpace A] [MeasurableSpace C]
  {ι : Type} [Fintype ι] {ρ : ℝ} {μ μ₀ ν : Measure A} {dc τ : Measure C}
  {ξ ℓ : A → ι → ℝ}

theorem torus_log_marginal (hξ : Measurable ξ)
    (hℓ : ∀ a i, ℓ a i = -Real.log (ξ a i))
    (hν : ν.map ξ = τ univ • Measure.pi (fun _ => torusNormMeasure)) :
    ν.map ℓ = τ univ • (volume : Measure (ι → ℝ)) := by
  have he : ℓ = (fun x : ι → ℝ => fun i => -Real.log (x i)) ∘ ξ :=
    funext fun a => funext (hℓ a)
  rw [he, ← Measure.map_map (torus_neg_log_pi ι).measurable hξ, hν, Measure.map_smul,
    (torus_neg_log_pi ι).map_eq]

theorem torus_product_marginal (hℓ : Measurable ℓ) (f : C × (ι → ℝ) → A)
    (hf : Measurable f) (hs : ∀ p, ℓ (f p) = p.2) (hm : (dc.prod volume).map f = μ) :
    μ.map ℓ = dc univ • (volume : Measure (ι → ℝ)) := by
  have he : ℓ ∘ f = Prod.snd := funext hs
  rw [← hm,Measure.map_map hℓ hf,he,Measure.map_snd_prod]

theorem torus_quotient_scale (F : Type*) [Field F] [NumberField F] (d : ℕ)
    (hr : 0 < ρ)
    (hm : μ = ENNReal.ofReal ((Real.sqrt |(discr F : ℝ)| ^ d)⁻¹) • μ₀)
    (ht : ν = ENNReal.ofReal ((Real.sqrt |(discr F : ℝ)| ^ d * ρ)⁻¹) • μ₀) :
    μ = ENNReal.ofReal ρ • ν := by
  rw [hm,ht,smul_smul,← ENNReal.ofReal_mul hr.le,mul_inv_rev,← mul_assoc,
    mul_inv_cancel₀ hr.ne',one_mul]

theorem torus_marginal_mass (hr : 0 < ρ) (h : μ = ENNReal.ofReal ρ • ν)
    (hμ : μ.map ℓ = dc univ • (volume : Measure (ι → ℝ)))
    (hν : ν.map ℓ = τ univ • (volume : Measure (ι → ℝ))) :
    dc.real univ = ρ * τ.real univ := by
  rw [h,Measure.map_smul,hν,smul_smul] at hμ
  have hbox : (volume : Measure (ι → ℝ)) (Icc 0 1) = 1 := by
    simp [Real.volume_Icc_pi]
  have he := congrArg (fun m : Measure (ι → ℝ) => m (Icc 0 1)) hμ.symm
  simp only [Measure.smul_apply,smul_eq_mul,hbox,mul_one] at he
  rw [measureReal_def,he,ENNReal.toReal_mul,ENNReal.toReal_ofReal hr.le,measureReal_def]

/-- Use the canonical disintegration in the positive norm coordinates,
and Ono's formula for the canonical mass. The discriminant factor
is common to the two quotient measures before disintegration. -/
theorem torus_norm_mass (F : Type*) [Field F] [NumberField F] (d : ℕ)
    (hr : 0 < ρ) (hξ : Measurable ξ) (hℓ : Measurable ℓ)
    (hlog : ∀ a i, ℓ a i = -Real.log (ξ a i))
    (hm : μ = ENNReal.ofReal ((Real.sqrt |(discr F : ℝ)| ^ d)⁻¹) • μ₀)
    (ht : ν = ENNReal.ofReal ((Real.sqrt |(discr F : ℝ)| ^ d * ρ)⁻¹) • μ₀)
    (f : C × (ι → ℝ) → A) (hf : Measurable f)
    (hs : ∀ p, ℓ (f p) = p.2) (hprod : (dc.prod volume).map f = μ)
    (hν : ν.map ξ = τ univ • Measure.pi (fun _ => torusNormMeasure))
    {iT sT : ℕ} (hi : 0 < iT) (hsT : 0 < sT) (hOno : τ.real univ = (iT : ℝ) / sT) :
    IsFiniteMeasure dc ∧ 0 < dc.real univ ∧ dc.real univ = ρ * (iT : ℝ) / sT := by
  have hpos : 0 < ρ * (iT : ℝ) / sT :=
    div_pos (mul_pos hr (Nat.cast_pos.mpr hi)) (Nat.cast_pos.mpr hsT)
  have hmass : dc.real univ = ρ * (iT : ℝ) / sT := by
    rw [torus_marginal_mass hr (torus_quotient_scale F d hr hm ht)
    (torus_product_marginal hℓ f hf hs hprod) (torus_log_marginal hξ hlog hν),
      hOno,mul_div_assoc]
  have hp := hpos.trans_eq hmass.symm
  exact ⟨⟨(ENNReal.toReal_pos_iff.mp hp).2⟩,hp,hmass⟩

end Manin
