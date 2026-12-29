import HilbertMixedBound

/-! §25. At a good unit the normalized regular integral is exactly one.
The general local support also forces the denominator condition on t. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "μv" => localHaar w.maximalIdeal
variable (ν : Measure (fieldAt w)) (mass : ν (unitShell w) = 1)
    (τ : fieldAt w → ℂ) (hc : BallConductor (F:=F) w τ 0)

include hc in
theorem mixed_regular_unit_indicator (t : K) (ht : ‖t‖ = 1) :
    mixedRegularGood w τ t 0 =
      ((unitShell w) ×ˢ Metric.closedBall (0:K) 1).indicator (fun _ => (1:ℂ)) := by
  funext p
  rcases p with ⟨z,b⟩
  have he : (z,b) ∈ (unitShell w) ×ˢ Metric.closedBall (0:K) 1 ↔
      ‖z‖ = 1 ∧ ‖b‖ ≤ 1 := by
    simp only [Set.mem_prod,unitShell,Set.mem_setOf_eq,Metric.mem_closedBall,dist_zero_right]
  simp only [mixedRegularGood,sphericalMatrix,mixed_regular_unit w z t b ht,Set.indicator,he]
  split
  · rename_i h
    simp [hc.trivial b (by simpa using h.2),shellWeight]
  simp

include mass hc in
theorem mixed_regular_unit_value (t : K) (ht : ‖t‖ = 1) :
    (∫ p, mixedRegularGood w τ t 0 p ∂ν.prod μv) = 1 ∧
    (∫ p, ‖mixedRegularGood w τ t 0 p‖ ∂ν.prod μv) = 1 := by
  let U := unitShell w ×ˢ Metric.closedBall (0:K) 1
  have hm : MeasurableSet U :=
    (isClosed_eq continuous_norm continuous_const).measurableSet.prod
      Metric.isClosed_closedBall.measurableSet
  have hv : (ν.prod μv).real U = 1 := by
    unfold U
    rw [measureReal_def,Measure.prod_prod,mass,one_mul]
    exact unit_radius w
  rw [mixed_regular_unit_indicator w τ hc t ht]
  have he (p : K × K) :
      ‖U.indicator (fun _ => (1:ℂ)) p‖ = U.indicator (fun _ => (1:ℝ)) p := by
    simp only [Set.indicator]; split <;> simp
  change (∫ p, U.indicator (fun _ => (1:ℂ)) p ∂ν.prod μv) = 1 ∧
    (∫ p, ‖U.indicator (fun _ => (1:ℂ)) p‖ ∂ν.prod μv) = 1
  simp_rw [he]
  constructor <;> rw [integral_indicator hm,setIntegral_const,hv,one_smul]

theorem mixed_regular_vanish (t : K) (r : ℕ) (ht : q^r < ‖t‖) :
    mixedRegularGood w τ t r = 0 := by
  have hq : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  funext p
  have h : ¬ integralMatrix w (mixedMatrix p.1 (some t) p.2) r := by
    intro ha
    obtain ⟨j,_,hj,_⟩ := (mixed_regular_shell w p.1 t p.2 r).mp ha
    apply (not_le_of_gt ht)
    rw [← Real.rpow_natCast]
    exact hj.trans (Real.rpow_le_rpow_of_exponent_le hq.le (sub_le_self _ (by positivity)))
  simp [mixedRegularGood,sphericalMatrix,h]

end QuadraticTwists.Hilbert.Hecke
