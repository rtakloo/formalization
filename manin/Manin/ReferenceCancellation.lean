import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Ring

/-! Lemma 3.2, step 1. Cancellation of the linear terms in the integral-point mass. -/

namespace Manin
open Filter Topology Asymptotics

/-- The normalized orders of G and H have linear coefficients -g and -h.
The inverse local convergence factor has coefficient g-h. Here r is the reciprocal
residue cardinality. No assumption on the denominator at small indices is required. -/
theorem reference_cancellation {r g h G H L : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0))
    (hg : g =O[atTop] (fun _ => (1 : ℝ))) (hh : h =O[atTop] (fun _ => (1 : ℝ)))
    (hG : (fun n => G n - (1 - g n * r n)) =O[atTop] (fun n => r n ^ (2 : ℕ)))
    (hH : (fun n => H n - (1 - h n * r n)) =O[atTop] (fun n => r n ^ (2 : ℕ)))
    (hL : (fun n => L n - (1 - (h n - g n) * r n)) =O[atTop] (fun n => r n ^ (2 : ℕ))) :
    ((fun n => L n * G n / H n - 1) =O[atTop] (fun n => r n ^ (2 : ℕ))) ∧
      ((fun n => L n - 1) =O[atTop] r) := by
  have hrO : r =O[atTop] (fun _ => (1 : ℝ)) := hr.isBigO_one ℝ
  have hid : r =O[atTop] r := isBigO_refl _ _
  have hr2 : (fun n => r n ^ 2) =O[atTop] r := by
    simpa only [pow_two, one_mul] using hrO.mul hid
  have hlin : ∀ {T t : ℕ → ℝ}, t =O[atTop] (fun _ => (1 : ℝ)) →
      (fun n => T n - (1 - t n * r n)) =O[atTop] (fun n => r n ^ 2) →
      (fun n => T n - 1) =O[atTop] r := by
    intro T t ht hT
    have ht' : (fun n => t n * r n) =O[atTop] r := by simpa only [one_mul] using ht.mul hid
    exact ((hT.trans hr2).sub ht').congr_left (fun n => by ring)
  have hL' := hlin (T := L) (hh.sub hg) hL
  have hG' := hlin (T := G) hg hG
  have hH' := hlin (T := H) hh hH
  have ht : Tendsto H atTop (𝓝 1) := by
    simpa only [zero_add, sub_add_cancel] using (hH'.trans_tendsto hr).add_const (1 : ℝ)
  have hInv : (fun n => (H n)⁻¹) =O[atTop] (fun _ => (1 : ℝ)) :=
    (ht.inv₀ one_ne_zero).isBigO_one ℝ
  have hprod : (fun n => L n * G n - H n) =O[atTop] (fun n => r n ^ 2) := by
    have hcross : (fun n => (L n - 1) * (G n - 1)) =O[atTop] (fun n => r n ^ 2) := by
      simpa only [pow_two] using hL'.mul hG'
    exact (((hcross.add hL).add hG).sub hH).congr_left (fun n => by ring)
  refine ⟨?_, hL'⟩
  have hfinal : (fun n => (L n * G n - H n) * (H n)⁻¹) =O[atTop] (fun n => r n ^ 2) := by
    simpa only [mul_one] using hprod.mul hInv
  apply hfinal.congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [ht.eventually_ne one_ne_zero] with n hn
  simp [sub_mul, mul_inv_cancel₀ hn, div_eq_mul_inv]

end Manin
