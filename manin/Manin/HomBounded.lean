import Manin.HomPeriod
import Mathlib.MeasureTheory.Integral.Prod

/-! Bounded tests give actual integrable periods at every lift. -/
namespace Manin
open MeasureTheory Filter

variable {G H A Q : Type*} [Group G] [Group H] [AddCommGroup A]
    [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableSpace Q]
    (ι : H →* G) (L : H →* Multiplicative A) (π : Measure Q) [IsProbabilityMeasure π]
    (s : Q → L.ker) {Ψ : G → ℝ} {C : ℝ}

theorem hom_period_bounded (hs : Measurable (fun q => ι (s q).val))
    (hm : Measurable Ψ) (hC : ∀ g, ‖Ψ g‖ ≤ C) :
    Measurable (homPeriod ι L π s Ψ) ∧
      ∀ g, Integrable (fun q => Ψ (ι (s q).val * g)) π ∧ ‖homPeriod ι L π s Ψ g‖ ≤ C := by
  have ht : Measurable (fun x : G × Q => Ψ (ι (s x.2).val * x.1)) :=
    hm.comp ((hs.comp measurable_snd).mul measurable_fst)
  refine ⟨ht.stronglyMeasurable.integral_prod_right'.measurable,fun g => ?_⟩
  have h : ∀ᵐ q ∂π, ‖Ψ (ι (s q).val * g)‖ ≤ C := Eventually.of_forall fun _ => hC _
  refine ⟨(integrable_const C).mono' (hm.comp (hs.mul measurable_const)).aestronglyMeasurable h,?_⟩
  simpa only [homPeriod,measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using norm_integral_le_of_norm_le_const h

end Manin
