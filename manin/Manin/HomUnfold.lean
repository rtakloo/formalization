import Manin.HomDensity
import Mathlib.MeasureTheory.Integral.Prod

/-! Proposition 13.1, nonnegative tests. The base consists of the
adelic orbit and character coordinates. The mass of the stabilizer
is outside the integral against the normalized kernel law. -/
namespace Manin
open MeasureTheory Filter
open scoped ENNReal

variable {G Y A Q : Type*} [MeasurableSpace G] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace Q] {dg : Measure G}
    (ν : Measure Y) (da : Measure A) [SFinite da]
    (π : Measure Q) [IsProbabilityMeasure π] (τ : ℝ≥0∞)
    {h : G → ℝ} {b : G → Y × A} {s : (Y × A) × Q → G}

theorem hom_unfold_nonneg (hh : Measurable h) (hb : Measurable b) (hs : Measurable s)
    (he : ∀ x, b (s x) = x.1)
    (hd : dg.withDensity (fun g => ENNReal.ofReal (Real.exp (-h g))) =
      τ • (((ν.prod da).prod π).map s))
    {Φ : Y × A → ℝ≥0∞} {Ψ : G → ℝ≥0∞} (hΦ : Measurable Φ) (hΨ : Measurable Ψ) :
    (∫⁻ g, Φ (b g) * ENNReal.ofReal (Real.exp (-h g)) * Ψ g ∂dg) =
      τ * ∫⁻ y, ∫⁻ a, Φ (y,a) * ∫⁻ q, Ψ (s ((y,a),q)) ∂π ∂da ∂ν := by
  let F := fun g => Φ (b g) * Ψ g
  have hm : Measurable F := (hΦ.comp hb).mul hΨ
  have h₀ : (∫⁻ g, Φ (b g) * ENNReal.ofReal (Real.exp (-h g)) * Ψ g ∂dg) =
      ∫⁻ g, F g ∂dg.withDensity (fun g => ENNReal.ofReal (Real.exp (-h g))) := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hh.neg.exp.ennreal_ofReal hm]
    exact lintegral_congr fun g => by simp only [Pi.mul_apply,F,mul_comm,mul_assoc,mul_left_comm]
  rw [h₀,hd,lintegral_smul_measure,lintegral_map hm hs]
  congr 1
  have hF : Measurable (fun x => F (s x)) := hm.comp hs
  rw [lintegral_prod _ hF.aemeasurable,
    lintegral_prod _ hF.lintegral_prod_right'.aemeasurable]
  simp only [F,he]
  exact lintegral_congr fun y => lintegral_congr fun a =>
    lintegral_const_mul _ (hΨ.comp (hs.comp (measurable_const.prodMk measurable_id)))

end Manin
