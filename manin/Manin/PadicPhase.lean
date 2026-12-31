import Manin.PadicShell
import Manin.PadicCharacter
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Lemma 6.3. Any local character with the indicated kernel is
continuous and has modulus one, independently of the choice of sign. -/
namespace Manin
open MeasureTheory ProbabilityTheory
variable {p : ℕ} [Fact p.Prime] {θ : AddChar ℚ_[p] ℂ}
    (hθ : ∀ x, θ x = 1 ↔ ‖x‖ ≤ 1)
include hθ

theorem padic_phase_equal {x y : ℚ_[p]} (h : ‖x - y‖ ≤ 1) : θ x = θ y := by
  rw [← div_eq_one_iff_eq (θ.val_isUnit _).ne_zero, ← AddChar.map_sub_eq_div]
  exact (hθ _).mpr h

theorem padic_phase_continuous : Continuous θ := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply ContinuousAt.congr (f := fun _ => θ x) continuousAt_const
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
  exact (padic_phase_equal hθ (by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hy).le)).symm

theorem padic_phase_norm (x : ℚ_[p]) : ‖θ x‖ = 1 := by
  obtain ⟨q,⟨n,a,ha⟩,hq⟩ := exists_padic_fraction x
  obtain ⟨Ψ,hΨ,_⟩ := exists_padic_shell_character hθ n
  have e : (q : ℚ_[p]) = (a : ℚ_[p]) / (p : ℚ_[p]) ^ n := by
    apply (eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))).mpr
    rw [mul_comm]
    exact_mod_cast ha
  rw [padic_phase_equal hθ hq,e,← hΨ,AddChar.norm_apply]

theorem padic_phase_integrable {G : Type*} [MeasurableSpace G] [TopologicalSpace G]
    [OpensMeasurableSpace G] {f : G → ℚ_[p]} (hf : Continuous f) (ω : Measure G) (U : Set G) :
    Integrable (fun x => θ (f x)) (cond ω U) :=
  (integrable_const (1 : ℝ)).mono' ((padic_phase_continuous hθ).comp hf).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (padic_phase_norm hθ (f x)).le)

end Manin
