import Manin.Specialization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! End of §6. A comparison between two finite angular sums. The
displacement and the change in cutoff contribute separate errors. -/

namespace Manin
open scoped Classical

variable {P : Type*}

theorem nil_sum_bound {s t : Finset P} {f : P → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hst : s ⊆ t) (hf : ∀ x ∈ s, ‖f x‖ ≤ C) :
    ‖∑ x ∈ s, f x‖ ≤ (t.card : ℝ) * C := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hf).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hst)) hC

theorem nil_angular_finite {s t l r w : Finset P} {f g : P → ℂ} {η C R : ℝ}
    (hη : 0 ≤ η) (hC : 0 ≤ C) (hR : 0 < R)
    (hls : l ⊆ s) (hlt : l ⊆ t) (hsr : s ⊆ r) (htr : t ⊆ r)
    (hsw : s ⊆ w) (htw : t ⊆ w)
    (hf : ∀ x ∈ w, ‖f x - g x‖ ≤ η) (hg : ∀ x ∈ w, ‖g x‖ ≤ C) :
    ‖(∑ x ∈ s, f x) / (R : ℂ) - (∑ x ∈ t, g x) / (R : ℂ)‖ ≤
      (w.card : ℝ) / R * η + ((r \ l).card : ℝ) / R * (2 * C) := by
  have hd (a : Finset P) (hla : l ⊆ a) (har : a ⊆ r) (haw : a ⊆ w) :
      ‖(∑ x ∈ a, g x) - (∑ x ∈ l, g x)‖ ≤ ((r \ l).card : ℝ) * C := by
    rw [← Finset.sum_sdiff_eq_sub hla]
    exact nil_sum_bound hC (Finset.sdiff_subset_sdiff har (Finset.Subset.refl _))
      fun x hx => hg x (haw (Finset.mem_sdiff.mp hx).1)
  have hd₁ : ‖(∑ x ∈ s, f x) - (∑ x ∈ s, g x)‖ ≤ (w.card : ℝ) * η := by
    rw [← Finset.sum_sub_distrib]
    exact nil_sum_bound hη hsw (fun x hx => hf x (hsw hx))
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  have hd₂ := (norm_sub_le_norm_sub_add_norm_sub (∑ x ∈ s, g x) (∑ x ∈ l, g x)
    (∑ x ∈ t, g x)).trans (add_le_add (hd s hls hsr hsw)
      (by rw [norm_sub_rev]; exact hd t hlt htr htw :
        ‖(∑ x ∈ l, g x) - (∑ x ∈ t, g x)‖ ≤ ((r \ l).card : ℝ) * C))
  refine (div_le_div_of_nonneg_right ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add hd₁ hd₂)) hR.le).trans (le_of_eq ?_)
  ring

end Manin
