import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp

namespace Manin
open Complex Set Filter Topology
open scoped Real

/-- A continuous one-parameter subgroup of the circle has a real frequency. -/
theorem unitary_frequency (f : ℝ → ℂ) (hc : Continuous f) (hn : ∀ x, ‖f x‖ = 1)
    (hz : f 0 = 1) (hm : ∀ x y, f (x + y) = f x * f y) :
    ∃ t : ℝ, ∀ x : ℝ, f x = exp ((t * x : ℝ) * I) := by
  have hpos : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < (f x).re :=
    (continuous_re.comp hc).continuousAt.eventually (lt_mem_nhds (by simp [hz]))
  obtain ⟨ε, he, hε⟩ := Metric.eventually_nhds_iff.mp hpos
  let a := ε / 2
  have ha : 0 < a := half_pos he
  let t := arg (f a) / a
  let g (x : ℝ) := exp ((t * x : ℝ) * I)
  have gz : g 0 = 1 := by simp [g]
  have gm (x y : ℝ) : g (x + y) = g x * g y := by
    simp only [g, mul_add, ofReal_add, add_mul, exp_add]
  let S : AddSubgroup ℝ := {
    carrier := {x | f x = g x}
    zero_mem' := hz.trans gz.symm
    add_mem' := fun {x y} (hx : f x = g x) (hy : f y = g y) => by rw [mem_setOf, hm, gm, hx, hy]
    neg_mem' := fun {x} (hx : f x = g x) => by
      change f (-x) = g (-x)
      apply mul_left_cancel₀ (exp_ne_zero ((t * x : ℝ) * I))
      change g x * f (-x) = g x * g (-x)
      rw [← gm, ← hx, ← hm, add_neg_cancel, hz, gz] }
  have haS : a ∈ S := by
    change f a = exp ((t * a : ℝ) * I)
    rw [show t * a = arg (f a) from div_mul_cancel₀ _ ha.ne']
    simpa only [hn, ofReal_one, one_mul] using (norm_mul_exp_arg_mul_I (f a)).symm
  have hd : Dense (S : Set ℝ) := by
    apply S.dense_of_no_min
    · intro h
      exact ha.ne' (by simpa [h] using haS)
    rintro ⟨x, ⟨hx, hp⟩, hleast⟩
    have hxa : x ≤ a := hleast ⟨haS, ha⟩
    have hr : 0 < (f (x / 2)).re := by
      apply hε
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hp)]
      dsimp [a] at hxa
      linarith
    have hg : 0 ≤ (g (x / 2)).re := by
      simp only [g, exp_ofReal_mul_I_re]
      apply Real.cos_nonneg_of_mem_Icc
      have ht : |t * (x / 2)| ≤ π / 2 := by
        rw [abs_mul, abs_of_pos (half_pos hp)]
        calc
          _ ≤ |t| * (a / 2) := by gcongr
          _ = |arg (f a)| / 2 := by
            rw [← mul_div_assoc, show |t| * a = |t * a| by rw [abs_mul, abs_of_pos ha],
              show t * a = arg (f a) from div_mul_cancel₀ _ ha.ne']
          _ ≤ _ := by gcongr; exact abs_arg_le_pi _
      exact abs_le.mp ht
    have hh : x / 2 ∈ S := by
      change f (x / 2) = g (x / 2)
      have hs : f (x / 2) ^ 2 = g (x / 2) ^ 2 := by
        rw [sq, sq, ← hm, ← gm, add_halves]
        exact hx
      refine (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_right fun h => ?_
      rw [h, neg_re] at hr
      linarith
    exact (not_le_of_gt (half_lt_self hp)) (hleast ⟨hh, half_pos hp⟩)
  exact ⟨t, fun x => closure_minimal
    (show (S : Set ℝ) ⊆ {x | f x = g x} from fun _ h => h) (isClosed_eq hc (show Continuous g by unfold g; fun_prop)) (hd x)⟩

end Manin
