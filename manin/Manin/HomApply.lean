import Manin.HomIntegral

/-! Proposition 13.1 from the right Haar disintegration. The section
s is indexed by the actual logarithm of the stabilizer, while b keeps
the orbit point and the geometric height coordinates. -/

namespace Manin
open MeasureTheory
open scoped ENNReal

variable {G Y A Q : Type*} [MeasurableSpace G] [MeasurableSpace Y]
    [AddCommGroup A] [MeasurableSpace A] [MeasurableSub₂ A]
    [MeasurableAdd A] [MeasurableNeg A] [MeasurableSpace Q] {dg : Measure G}
    (ν : Measure Y) [SFinite ν] (da : Measure A) [SFinite da]
    [da.IsAddLeftInvariant] [da.IsNegInvariant]
    (π : Measure Q) [IsProbabilityMeasure π] (τ : ℝ≥0∞)
    {h : G → ℝ} {b : G → Y × A} {s : (Y × A) × Q → G} {a₀ : Y → A}
    (hh : Measurable h) (hb : Measurable b) (ha : Measurable a₀) (hs : Measurable s)
    (he : ∀ y a q, b (s ((y,a),q)) = (y,a₀ y - a))
    (hd : dg = (τ • (((ν.prod da).prod π).map s)).withDensity
      (fun g => ENNReal.ofReal (Real.exp (h g))))

include hh hb ha hs he hd

theorem hom_apply_nonneg {Φ : Y × A → ℝ≥0∞} {Ψ : G → ℝ≥0∞}
    (hΦ : Measurable Φ) (hΨ : Measurable Ψ) :
    (∫⁻ g, Φ (b g) * ENNReal.ofReal (Real.exp (-h g)) * Ψ g ∂dg) =
      τ * ∫⁻ y, ∫⁻ a, Φ (y,a) * ∫⁻ q, Ψ (s ((y,a₀ y - a),q)) ∂π ∂da ∂ν := by
  have ht := hom_character_shift ν da π ha
  refine hom_unfold_nonneg ν da π τ hh hb (hs.comp ht.measurable) ?_
    (hom_density_shift ν da π τ hh ha hs hd) hΦ hΨ
  rintro ⟨⟨y,a⟩,q⟩
  simp only [Function.comp_apply,he,sub_sub_cancel]

theorem hom_apply_integral (ht₀ : τ ≠ 0) (ht₁ : τ ≠ ∞)
    {Φ : Y × A → ℂ} {Ψ : G → ℂ} (hΦ : Measurable Φ) (hΨ : Measurable Ψ)
    (hi : Integrable (fun g => Real.exp (-h g) • (Φ (b g) * Ψ g)) dg) :
    (∫ g, Real.exp (-h g) • (Φ (b g) * Ψ g) ∂dg) =
      τ.toReal • ∫ y, ∫ a, Φ (y,a) * (∫ q, Ψ (s ((y,a₀ y - a),q)) ∂π) ∂da ∂ν := by
  have ht := hom_character_shift ν da π ha
  refine hom_unfold_integral ν da π τ ht₀ ht₁ hh hb (hs.comp ht.measurable) ?_
    (hom_density_shift ν da π τ hh ha hs hd) hΦ hΨ hi
  rintro ⟨⟨y,a⟩,q⟩
  simp only [Function.comp_apply,he,sub_sub_cancel]

end Manin
