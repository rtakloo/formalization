import HilbertMixedTorus

/-! §25. The absolute integral controls the passage to product Haar. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "μ" => localHaar w.maximalIdeal
attribute [local instance] localMeas localBorel localProper hHaar
variable (ν : Measure (fieldAt w)) [SFinite ν]
    (inv : ∀ a : (fieldAt w), a ≠ 0 → MeasurePreserving (fun z => a*z) ν ν)
    (mass : ν (unitShell w) = 1) (τ : (fieldAt w) → ℂ) (hc : BallConductor (F:=F) w τ 0)

def mixedGood (r : ℕ) (p : K × K) : ℂ :=
  τ p.2 * sphericalMatrix w r (mixedMatrix p.1 none p.2)

include hc in
theorem mixed_good_measurable (r : ℕ) : Measurable (mixedGood w τ r) := by
  unfold mixedGood
  apply Measurable.mul ((conductor_character w hc).1.measurable.comp measurable_snd)
  simp_rw [mixed_fiber_sum]
  apply Finset.measurable_sum
  intro j _
  apply Measurable.mul
  · exact Measurable.ite (measurableSet_eq_fun measurable_fst.norm measurable_const)
      measurable_const measurable_const
  · exact (measurable_const.indicator Metric.isClosed_closedBall.measurableSet).comp measurable_snd

include inv mass hc in
theorem mixed_good_integral (r : ℕ) :
    Integrable (mixedGood w τ r) (ν.prod μ) ∧
    (∫ p, mixedGood w τ r p ∂ν.prod μ) = (shellWeight w r : ℂ) ∧
    (∫ p, ‖mixedGood w τ r p‖ ∂ν.prod μ) =
      ∑ j ∈ range (r+1), q^(r-j) * shellWeight w r := by
  obtain ⟨hi,he⟩ := mixed_torus_absolute w ν inv mass hc r
  have h : Integrable (mixedGood w τ r) (ν.prod μ) :=
    (integrable_prod_iff (mixed_good_measurable w τ hc r).aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall (fun z => (mixed_fiber_absolute w hc z r).1),hi⟩
  exact ⟨h,(integral_prod _ h).trans (mixed_torus w ν inv mass hc r),
    (integral_prod _ h.norm).trans he⟩

end QuadraticTwists.Hilbert.Hecke
