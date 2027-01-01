import Manin.HomShift
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Proposition 13.1, Steps 3–4. The right Tamagawa density has the
positive exponent. Multiplication by the counting weight cancels it
before the character variables are changed. -/
namespace Manin
open MeasureTheory Filter
open scoped ENNReal

variable {G : Type*} [MeasurableSpace G] {h : G → ℝ} {dg μ : Measure G}

theorem hom_density_cancel (hh : Measurable h)
    (hd : dg = μ.withDensity (fun g => ENNReal.ofReal (Real.exp (h g)))) :
    dg.withDensity (fun g => ENNReal.ofReal (Real.exp (-h g))) = μ := by
  rw [hd,← withDensity_mul _ hh.exp.ennreal_ofReal hh.neg.exp.ennreal_ofReal]
  have he : (fun g => ENNReal.ofReal (Real.exp (h g)) * ENNReal.ofReal (Real.exp (-h g))) =
      (1 : G → ℝ≥0∞) := by
    funext g; simp only [Pi.one_apply]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,add_neg_cancel,Real.exp_zero,
      ENNReal.ofReal_one]
  change μ.withDensity (fun g => ENNReal.ofReal (Real.exp (h g)) *
    ENNReal.ofReal (Real.exp (-h g))) = μ
  rw [he,withDensity_one]

variable {Y A Q : Type*} [MeasurableSpace Y] [AddCommGroup A] [MeasurableSpace A]
    [MeasurableSub₂ A] [MeasurableAdd A] [MeasurableNeg A] [MeasurableSpace Q] (ν : Measure Y) [SFinite ν]
    (da : Measure A) [SFinite da] [da.IsAddLeftInvariant] [da.IsNegInvariant]
    (π : Measure Q) [SFinite π] {a₀ : Y → A}
    {s : (Y × A) × Q → G} (τ : ℝ≥0∞)

theorem hom_density_shift (hh : Measurable h) (ha : Measurable a₀) (hs : Measurable s)
    (hd : dg = (τ • (((ν.prod da).prod π).map s)).withDensity
      (fun g => ENNReal.ofReal (Real.exp (h g)))) :
    dg.withDensity (fun g => ENNReal.ofReal (Real.exp (-h g))) =
      τ • (((ν.prod da).prod π).map (fun x => s ((x.1.1,a₀ x.1.1-x.1.2),x.2))) := by
  rw [hom_character_map ν da π ha hs]
  exact hom_density_cancel hh hd

end Manin
