import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Proposition 11.1. First multiply each coordinate by its positive
weight. Then keep the last n scaled coordinates and use their sum
plus the remaining coordinate as the logarithmic height. -/
namespace Manin
open MeasureTheory Set

noncomputable def bigOrthantBase (n : ℕ) :
    (Fin (n+1) → ℝ) ≃L[ℝ] ((Fin n → ℝ) × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    ({ toFun := fun x => ((fun j => x j.succ),(∑ j : Fin n, x j.succ) + x 0)
       invFun := fun t => Fin.cons (α := fun _ : Fin (n+1) => ℝ) (t.2 - ∑ j, t.1 j) t.1
       left_inv := by
         intro x
         funext j
         refine Fin.cases ?_ (fun i => ?_) j
         · simp
         · simp
       right_inv := by
         rintro ⟨x,y⟩
         refine Prod.ext (funext fun j => ?_) ?_
         · simp
         · simp only [Fin.cons_succ,Fin.cons_zero]
           ring
       map_add' := by
         intro x y
         refine Prod.ext rfl ?_
         change (∑ j : Fin n, (x j.succ + y j.succ)) + (x 0 + y 0) =
           ((∑ j : Fin n, x j.succ) + x 0) + ((∑ j : Fin n, y j.succ) + y 0)
         rw [Finset.sum_add_distrib]
         ring
       map_smul' := by
         intro c x
         refine Prod.ext rfl ?_
         change (∑ j : Fin n, c * x j.succ) + c * x 0 = c * ((∑ j : Fin n, x j.succ) + x 0)
         rw [← Finset.mul_sum,mul_add] } :
       (Fin (n+1) → ℝ) ≃ₗ[ℝ] ((Fin n → ℝ) × ℝ))

theorem big_orthant_base_preserving (n : ℕ) :
    MeasurePreserving (bigOrthantBase n) volume ((volume : Measure (Fin n → ℝ)).prod volume) := by
  let g := fun (x : Fin n → ℝ) (y : ℝ) => (∑ j, x j) + y
  have hm : Measurable (Function.uncurry g) := by
    change Measurable (fun p : (Fin n → ℝ) × ℝ => (∑ j, p.1 j) + p.2)
    fun_prop
  have hg (x : Fin n → ℝ) : (volume : Measure ℝ).map (g x) = volume :=
    map_add_left_eq_self volume (∑ j, x j)
  have hs := (MeasurePreserving.id (volume : Measure (Fin n → ℝ))).skew_product hm
    (Filter.Eventually.of_forall hg)
  have hp := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have hw := Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (Fin n → ℝ)))
  have he : (fun x : Fin (n+1) → ℝ => ((fun j : Fin n => x j.succ),x 0)) =
      Prod.swap ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0) := by
    funext x
    refine Prod.ext (funext fun j => ?_) rfl
    change x j.succ = x ((0 : Fin (n+1)).succAbove j)
    rw [Fin.succAbove_zero]
  have ht : MeasurePreserving (fun x : Fin (n+1) → ℝ =>
      ((fun j : Fin n => x j.succ),x 0)) volume ((volume : Measure (Fin n → ℝ)).prod volume) :=
    by rw [he]; exact hw.comp hp
  exact hs.comp ht

variable {n : ℕ} (ℓ : Fin (n+1) → ℝ) (hℓ : ∀ j, 0 < ℓ j)

noncomputable def bigOrthantScale (hℓ : ∀ j, 0 < ℓ j) :
    (Fin (n+1) → ℝ) ≃L[ℝ] (Fin (n+1) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    ({ toFun := fun x j => ℓ j * x j
       invFun := fun x j => x j / ℓ j
       left_inv := fun x => funext fun j => mul_div_cancel_left₀ (x j) (hℓ j).ne'
       right_inv := fun x => funext fun j => mul_div_cancel₀ (x j) (hℓ j).ne'
       map_add' := fun x y => funext fun j => mul_add (ℓ j) (x j) (y j)
       map_smul' := fun c x => funext fun j => mul_left_comm (ℓ j) c (x j) } :
       (Fin (n+1) → ℝ) ≃ₗ[ℝ] (Fin (n+1) → ℝ))

noncomputable def bigOrthantChart (hℓ : ∀ j, 0 < ℓ j) :
    (Fin (n+1) → ℝ) ≃L[ℝ] ((Fin n → ℝ) × ℝ) :=
  (bigOrthantScale ℓ hℓ).trans (bigOrthantBase n)

theorem big_orthant_height (x : Fin (n+1) → ℝ) :
    (bigOrthantChart ℓ hℓ x).2 = ∑ j, ℓ j * x j := by
  change (∑ j : Fin n, ℓ j.succ * x j.succ) + ℓ 0 * x 0 = _
  rw [Fin.sum_univ_succ,add_comm]

theorem big_orthant_scale_map :
    (volume : Measure (Fin (n+1) → ℝ)).map (bigOrthantScale ℓ hℓ) =
      ENNReal.ofReal (1 / ∏ j, ℓ j) • volume := by
  have hp : 0 < ∏ j, ℓ j := Finset.prod_pos (fun j _ => hℓ j)
  have hd : (Matrix.diagonal ℓ).det ≠ 0 := by rw [Matrix.det_diagonal]; exact hp.ne'
  have he : ⇑(bigOrthantScale ℓ hℓ) = ⇑(Matrix.toLin' (Matrix.diagonal ℓ)) :=
    funext fun x => funext fun j => (Matrix.mulVec_diagonal ℓ x j).symm
  rw [he,Real.map_matrix_volume_pi_eq_smul_volume_pi hd,Matrix.det_diagonal,
    abs_of_pos (inv_pos.mpr hp),one_div]

theorem big_orthant_map :
    (volume : Measure (Fin (n+1) → ℝ)).map (bigOrthantChart ℓ hℓ) =
      (ENNReal.ofReal (1 / ∏ j, ℓ j) • (volume : Measure (Fin n → ℝ))).prod volume := by
  change volume.map (bigOrthantBase n ∘ bigOrthantScale ℓ hℓ) = _
  rw [← Measure.map_map (bigOrthantBase n).continuous.measurable
    (bigOrthantScale ℓ hℓ).continuous.measurable,big_orthant_scale_map,Measure.map_smul,
    (big_orthant_base_preserving n).map_eq]
  ext s hs
  rw [Measure.smul_apply,Measure.prod_apply hs,Measure.prod_apply hs,lintegral_smul_measure]

theorem big_orthant_unit (x : Fin n → ℝ) :
    (∀ j, 0 ≤ (bigOrthantChart ℓ hℓ).symm (x,1) j) ↔
      (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1 := by
  let u := (bigOrthantChart ℓ hℓ).symm (x,1)
  have ht : ((fun j : Fin n => ℓ j.succ * u j.succ),
      (∑ j : Fin n, ℓ j.succ * u j.succ) + ℓ 0 * u 0) = (x,1) :=
    (bigOrthantChart ℓ hℓ).apply_symm_apply (x,1)
  obtain ⟨hs,hz⟩ := Prod.mk.inj ht
  have hh (j : Fin n) : ℓ j.succ * u j.succ = x j := congrFun hs j
  simp only [hh] at hz
  change (∀ j, 0 ≤ u j) ↔ _
  rw [Fin.forall_iff_succ]
  have hs' (j : Fin n) : 0 ≤ u j.succ ↔ 0 ≤ x j := by
    rw [← hh j,mul_nonneg_iff_of_pos_left (hℓ _)]
  rw [forall_congr' hs',← mul_nonneg_iff_of_pos_left (hℓ 0)]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨k,by linarith only [hz,h]⟩
  · rintro ⟨h,k⟩
    exact ⟨by linarith only [hz,k],h⟩

end Manin
