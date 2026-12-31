import Manin.RelativeChord
import Manin.RelativeMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Proposition 9.2, Step 4. Orthogonality up to a fixed frequency
bounds the mass near the mean direction. This avoids choosing angular
coordinates for the roots of unity. -/

namespace Manin
open scoped ComplexConjugate

theorem relative_direction (x : ℂ) : ∃ z : ℂ, ‖z‖ = 1 ∧ (z*x).re = ‖x‖ := by
  by_cases hx : x = 0
  · exact ⟨1,norm_one,by simp [hx]⟩
  have hn := norm_ne_zero_iff.mpr hx
  have hn' : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  refine ⟨conj x / (‖x‖ : ℂ),?_,?_⟩
  · rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      div_self hn]
  · rw [div_mul_eq_mul_div,Complex.conj_mul',sq,mul_div_cancel_right₀ _ hn',Complex.ofReal_re]

theorem relative_mean_bound {p N : ℕ} [Fact p.Prime]
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ ≠ 0) (hunit : ∀ b, ‖ψ b‖ = 1)
    (w : ZMod p → ℝ) (hw : ∀ b, 0 ≤ w b) (hs : ∑ b, w b = 1)
    {C : ℝ} (hcap : ∀ b, w b ≤ C / p) (hC : 4 * C ≤ N)
    (hn : 0 < N) (hnp : N ≤ p) :
    ‖∑ b, w b • ψ b‖ ≤ 1 - 1 / (8 * (N : ℝ)^2) := by
  let M := ∑ b, w b • ψ b
  obtain ⟨z,hz,hd⟩ := relative_direction M
  let A := fun b => ‖∑ i ∈ Finset.range N, (z * ψ b)^i‖^2
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hA : (∑ b, w b * A b) ≤ C * N := by
    calc
      _ ≤ ∑ b, (C / p) * A b :=
        Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hcap b) (sq_nonneg _)
      _ = C * N := by
        rw [← Finset.mul_sum,show ∑ b, A b = (p : ℝ) * N from
          relative_moment ψ hψ hunit z hz N hnp,← mul_assoc,div_mul_cancel₀ _ hp]
  have hB : (∑ b, w b * (1 - (z * ψ b).re)) = 1 - ‖M‖ := by
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,hs]
    rw [← hd]
    simp only [M,Finset.mul_sum,mul_smul_comm,Complex.re_sum,Complex.smul_re,smul_eq_mul]
  have hineq : (N : ℝ)^2 ≤ 2 * C * N + 4 * (N : ℝ)^4 * (1 - ‖M‖) := by
    calc
      _ = ∑ b, w b * (N : ℝ)^2 := by rw [← Finset.sum_mul,hs,one_mul]
      _ ≤ ∑ b, (2 * (w b * A b) + 4 * (N : ℝ)^4 * (w b * (1 - (z * ψ b).re))) := by
        apply Finset.sum_le_sum
        intro b _
        have h := relative_chord (z * ψ b) (by rw [norm_mul,hz,hunit,one_mul]) N
        exact (mul_le_mul_of_nonneg_left h (hw b)).trans_eq (by unfold A; ring)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hB,mul_assoc 2 C]
        exact add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num)) le_rfl
  have hn' : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  have hfinal : 1 ≤ (1 - ‖M‖) * (8 * (N : ℝ)^2) := by
    apply le_of_mul_le_mul_left _ (pow_pos hn' 2)
    linarith only [hineq,mul_le_mul_of_nonneg_right hC hn'.le]
  have hgap := (div_le_iff₀ (by positivity : 0 < 8 * (N : ℝ)^2)).mpr hfinal
  change ‖M‖ ≤ _
  linarith only [hgap]

end Manin
