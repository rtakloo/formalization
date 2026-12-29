import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import HilbertIsometricIntegral
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! §24. Evaluate the integrated translation of a finite-measure
indicator by testing against other finite-measure indicators.
The translate identity is only used almost everywhere at fixed g. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory
open scoped ENNReal InnerProductSpace
variable {G Y : Type} [TopologicalSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableSpace Y]
    {μ : Measure G} {ν : Measure Y} {f : G → ℂ}
    (a : G → Y → Y) (ha : Measurable (fun z : G × Y => a z.1 z.2))
    (hc : Continuous f) (hi : Integrable f μ)
    {s : Set Y} (hs : MeasurableSet s)

omit [SecondCountableTopology G] in
include ha hc hi hs in
theorem indicator_integrable {t : Set Y} (ht : ν t ≠ ∞) :
    Integrable (fun z : G × Y => f z.1 * s.indicator (fun _ => (1 : ℂ)) (a z.1 z.2))
      (μ.prod (ν.restrict t)) := by
  letI : IsFiniteMeasure (ν.restrict t) := ⟨by simpa using ht.lt_top⟩
  have hm : Measurable (fun z : G × Y => s.indicator (fun _ => (1 : ℂ)) (a z.1 z.2)) := ((measurable_const (a:=(1 : ℂ))).indicator hs).comp ha
  apply (hi.mul_prod (integrable_const (μ:=ν.restrict t) (1 : ℂ))).mono
    ((hc.measurable.comp measurable_fst).mul hm).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun z => ?_
  by_cases hz : a z.1 z.2 ∈ s <;> simp [hz]

variable [SFinite μ] [SigmaFinite ν]
local notation "H" => Lp ℂ 2 ν

include ha in
theorem indicator_integral_ae
    (hp : ∀ g, MeasurePreserving (a g) ν ν)
    (ρ : G → H ≃ₗᵢ[ℂ] H) (hr : ∀ v, Continuous (fun g => ρ g v))
    (he : ∀ g v, ∀ᵐ y ∂ν, ρ g v y = v (a g y)) (hν : ν s ≠ ∞) :
    ∀ᵐ y ∂ν, isometricIntegral ρ hr hc hi (indicatorConstLp 2 hs hν (1 : ℂ)) y =
      ∫ g, f g * s.indicator (fun _ => (1 : ℂ)) (a g y) ∂μ := by
  let v := indicatorConstLp 2 hs hν (1 : ℂ)
  let k := fun g y => f g * s.indicator (fun _ => (1 : ℂ)) (a g y)
  change (isometricIntegral ρ hr hc hi v : H) =ᵐ[ν] (fun y => ∫ g, k g y ∂μ)
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun t _ ht => integrableOn_Lp_of_measure_ne_top _ (by norm_num) ht.ne)
    (fun t _ ht => (indicator_integrable a ha hc hi hs ht.ne).integral_prod_right) ?_
  intro t ht hνt
  rw [← L2.inner_indicatorConstLp_one ht hνt.ne,isometricIntegral_pair,
    ← integral_integral_swap (f:=k) (indicator_integrable a ha hc hi hs hνt.ne)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun g => ?_
  dsimp only
  rw [L2.inner_indicatorConstLp_one,← integral_const_mul]
  have hv : ⇑v =ᵐ[ν] s.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [he g v,(hp g).quasiMeasurePreserving.ae hv] with y hy hz
  exact congrArg (f g * ·) (hy.trans hz)

end QuadraticTwists.Hilbert.Hecke
