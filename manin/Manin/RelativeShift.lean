import Manin.PadicShift
import Manin.PadicPhase
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Proposition 9.2, Step 4. On a noncritical residue cell the scaled
difference is an additive Haar coordinate. This also covers residue zero. -/
namespace Manin
open MeasureTheory

variable {p m : ℕ} [Fact p.Prime] {θ : AddChar ℚ_[p] ℂ}
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] [MeasurableAdd ℤ_[p]]

theorem relative_shift (hθ : ∀ x, θ x = 1 ↔ ‖x‖ ≤ 1) (hm : 1 < m)
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {D : Set X} (hd : MeasurableSet D)
    {f : X → ℚ_[p]} {c : ℚ_[p]} {r : X → ℤ_[p]} (hr : Measurable r)
    (hf : ∀ x ∈ D, (r x : ℚ_[p]) = (p : ℚ_[p]) ^ m * (f x - c))
    (σ : Measure ℤ_[p]) [σ.IsAddLeftInvariant] (b : ZMod p)
    (hlaw : (μ.restrict D).map r = σ.restrict {a | PadicInt.toZMod a = b}) :
    (∫ x in D, θ (f x) ∂μ) = 0 := by
  let F := fun a : ℤ_[p] => θ (c + (a : ℚ_[p]) / (p : ℚ_[p]) ^ m)
  have hcoe : Continuous (fun a : ℤ_[p] => (a : ℚ_[p])) := continuous_subtype_val
  have hF : Continuous F := (padic_phase_continuous hθ).comp
    (continuous_const.add (hcoe.div_const _))
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have he : Set.EqOn (fun x => θ (f x)) (fun x => F (r x)) D := by
    intro x hx
    dsimp only [F]
    rw [hf x hx,mul_div_cancel_left₀ _ (pow_ne_zero m hp),add_sub_cancel]
  rw [setIntegral_congr_fun hd he,← integral_map hr.aemeasurable hF.aestronglyMeasurable,hlaw]
  let ν := σ.restrict {a | PadicInt.toZMod a = b}
  let s := fun a : ℤ_[p] => a + (p : ℤ_[p]) ^ (m-1)
  let u := θ (1 / (p : ℚ_[p]))
  have hu : u ≠ 1 := by
    unfold u
    rw [Ne, hθ, one_div, norm_inv, padicNormE.norm_p, inv_inv, not_le]
    exact_mod_cast (Fact.out : p.Prime).one_lt
  have hq : (p : ℚ_[p]) ^ (m-1) / (p : ℚ_[p]) ^ m = 1 / (p : ℚ_[p]) := by
    rw [div_eq_div_iff (pow_ne_zero _ hp) hp,one_mul,← pow_succ,Nat.sub_add_cancel hm.le]
  have hs (a : ℤ_[p]) : F (s a) = u * F a := by
    dsimp only [F,s,u]
    rw [PadicInt.coe_add,PadicInt.coe_pow,PadicInt.coe_natCast,add_div,hq,
      ← AddChar.map_add_eq_mul,← add_assoc,add_comm _ (1 / (p : ℚ_[p]))]
  have hmp : MeasurePreserving s ν ν := padic_shift_preserving σ hm b
  have heq : (∫ a, F a ∂ν) = u * ∫ a, F a ∂ν := by
    calc
      _ = ∫ a, F (s a) ∂ν := by
        rw [← integral_map hmp.measurable.aemeasurable hF.aestronglyMeasurable,hmp.map_eq]
      _ = _ := by simp_rw [hs,integral_const_mul]
  exact (mul_eq_zero.mp (show (u - 1) * (∫ a, F a ∂ν) = 0 by
    rw [sub_mul,one_mul,← heq,sub_self])).resolve_left (sub_ne_zero.mpr hu)

end Manin
