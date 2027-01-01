import Manin.HomUnfold
import Mathlib.Analysis.Complex.Basic

/-! Proposition 13.1. The absolutely integrable formula permits
complex-valued tests, with the same orbit and kernel measures. -/
namespace Manin
open MeasureTheory Filter
open scoped ENNReal

variable {G Y A Q : Type*} [MeasurableSpace G] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace Q] {dg : Measure G}
    (ν : Measure Y) [SFinite ν] (da : Measure A) [SFinite da]
    (π : Measure Q) [IsProbabilityMeasure π] (τ : ℝ≥0∞)
    {h : G → ℝ} {b : G → Y × A} {s : (Y × A) × Q → G}

theorem hom_unfold_integral (ht : τ ≠ 0) (ht' : τ ≠ ∞)
    (hh : Measurable h) (hb : Measurable b) (hs : Measurable s)
    (he : ∀ x, b (s x) = x.1)
    (hd : dg.withDensity (fun g => ENNReal.ofReal (Real.exp (-h g))) =
      τ • (((ν.prod da).prod π).map s))
    {Φ : Y × A → ℂ} {Ψ : G → ℂ} (hΦ : Measurable Φ) (hΨ : Measurable Ψ)
    (hi : Integrable (fun g => Real.exp (-h g) • (Φ (b g) * Ψ g)) dg) :
    (∫ g, Real.exp (-h g) • (Φ (b g) * Ψ g) ∂dg) =
      τ.toReal • ∫ y, ∫ a, Φ (y,a) * (∫ q, Ψ (s ((y,a),q)) ∂π) ∂da ∂ν := by
  let F := fun g => Φ (b g) * Ψ g
  have hm : Measurable F := (hΦ.comp hb).mul hΨ
  let ρ := fun g => ENNReal.ofReal (Real.exp (-h g))
  have hr : Measurable ρ := hh.neg.exp.ennreal_ofReal
  have htop : ∀ᵐ g ∂dg, ρ g < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hr' : ∀ g, (ρ g).toReal = Real.exp (-h g) :=
    fun _ => ENNReal.toReal_ofReal (Real.exp_pos _).le
  have hi' : Integrable F (dg.withDensity ρ) := by
    rw [integrable_withDensity_iff_integrable_smul' hr htop]
    simp_rw [hr']
    exact hi
  have h₀ : (∫ g, Real.exp (-h g) • (Φ (b g) * Ψ g) ∂dg) =
      ∫ g, F g ∂dg.withDensity ρ := by
    rw [integral_withDensity_eq_integral_toReal_smul hr htop]
    simp_rw [hr']
    rfl
  change dg.withDensity ρ = _ at hd
  rw [hd,integrable_smul_measure ht ht',integrable_map_measure hm.aestronglyMeasurable
    hs.aemeasurable] at hi'
  have hi₁ : Integrable (fun x => F (s x)) ((ν.prod da).prod π) := hi'
  rw [h₀,hd,integral_smul_measure,integral_map hs.aemeasurable hm.aestronglyMeasurable,
    integral_prod _ hi₁,integral_prod _ hi₁.integral_prod_left]
  simp only [F,he,integral_const_mul]

end Manin
