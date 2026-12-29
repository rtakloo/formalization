import HilbertMixedGoodStages

/-! §25. The exponent-zero test on the unramified tail is the
indicator of the product of the unit shell and the integer ball. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w

def mixedBox := unitShell w ×ˢ Metric.closedBall (0:K) 1

theorem mixed_tail_indicator (τ : fieldAt w → ℂ) (hc : BallConductor (F:=F) w τ 0)
    (δ : Option K) (hd : ∀ t, δ = some t → t ≠ 0 → ‖t‖ = 1) :
    (fun p : K × K => τ p.2 * sphericalMatrix w 0 (mixedMatrix p.1 δ p.2)) =
      (mixedBox w).indicator (fun _ => (1:ℂ)) := by
  have hi : mixedGood w τ 0 = (mixedBox w).indicator (fun _ => (1:ℂ)) := by
    funext ⟨z,b⟩
    have hz : integralMatrix w (mixedMatrix z none b) 0 ↔ ‖z‖ = 1 ∧ ‖b‖ ≤ 1 := by
      simp [mixed_shell]
    simp only [mixedGood,sphericalMatrix,hz,Set.indicator,mixedBox,Set.mem_prod,
      unitShell,Set.mem_setOf_eq,Metric.mem_closedBall,dist_zero_right]
    split
    · rename_i h
      simp [hc.trivial b (by simpa using h.2),shellWeight]
    simp
  cases δ with
  | none => exact hi
  | some t =>
    by_cases ht : t = 0
    · subst t
      change mixedWeyl w τ 0 = _
      rw [mixed_weyl_invert,hi]
      funext ⟨z,b⟩
      simp [Function.comp_def,mixedBox,unitShell,Set.indicator,norm_inv]
    exact mixed_regular_unit_indicator w τ hc t (hd t rfl ht)

end QuadraticTwists.Hilbert.Hecke
