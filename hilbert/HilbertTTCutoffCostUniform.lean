import HilbertTTShiftCutoffSmooth
import HilbertUniformAxis

/-! §27, lines 6331–6334 and 6403–6409. The implied constant in (eq:qpois)
does not depend on the signs of the box. The negative cutoff axis is the
reflection of the positive one, and the axis cost is reflection invariant,
so the product of the axis costs is the `d`th power of a single constant
depending only on the integration order. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset Oscillation MeasureTheory
open scoped Classical

theorem tt_reflect_norm (n : ℕ) (f : ℝ → ℂ) :
    (∫ s, ‖iteratedDeriv n (fun x => f (-x)) s‖) = ∫ s, ‖iteratedDeriv n f s‖ := by
  simp only [iteratedDeriv_comp_neg,norm_smul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact integral_neg_eq_self (fun s => ‖iteratedDeriv n f s‖) volume

theorem tt_axis_cost_reflect (b : ℕ) (f : ℝ → ℂ) :
    axisCost b (fun x => f (-x)) = axisCost b f := by
  have h0 := tt_reflect_norm 0 f
  have h1 := tt_reflect_norm 1 f
  simp only [iteratedDeriv_zero,iteratedDeriv_one] at h0 h1
  unfold axisCost cost
  rw [h0,h1]
  simp only [tt_reflect_norm]

theorem tt_cutoff_cost_sign (b : ℕ) (σ : Bool) :
    axisCost b (ttCutoffAxis σ) = axisCost b (ttCutoffAxis true) := by
  cases σ
  · have h : ttCutoffAxis false = fun x => ttCutoffAxis true (-x) := by
      funext x
      simp [ttCutoffAxis,ttCutoffReal,ttCutoffSign]
    rw [h,tt_axis_cost_reflect]
  · rfl

theorem tt_cutoff_cost_uniform {ι : Type} [Fintype ι] (b : ℕ) (σ : ι → Bool) :
    (∏ v, axisCost b (ttCutoffAxis (σ v))) =
      (axisCost b (ttCutoffAxis true))^Fintype.card ι ∧
    0 ≤ axisCost b (ttCutoffAxis true) := by
  refine ⟨?_,axisCost_nonneg _ _⟩
  simp only [tt_cutoff_cost_sign,prod_const,card_univ]

end QuadraticTwists.Hilbert.Hecke
