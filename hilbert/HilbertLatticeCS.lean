import HilbertShiftSum

/-! §27. Weighted Cauchy on the enlarged rectangle followed by the
difference multiplicity bound. The majorant p can vanish off support.
Use σ(a)=(a,-a), w=1 first and σ(a)=(a,0), w=Ω second. -/
namespace QuadraticTwists.Hilbert.Boxes
open Finset Real
open scoped Classical
variable {L P : Type} [AddCommGroup L] [AddCommGroup P]

theorem lattice_cs (B T : Finset P) (S R : Finset L) (σ : L →+ P)
    (f A : P → ℂ) (w p : P → ℝ)
    (h : ∀ b ∈ S, ∀ z ∈ T, z-σ b ∈ B) (hs : ∀ z, z ∉ T → f z = 0)
    (hw : ∀ b ∈ S, ∀ z, w (z+σ b) = w z)
    (ha : ∀ b ∈ S, ∀ z, A (z+σ b) = A z)
    (hn : ∀ z ∈ B, 0 ≤ w z)
    (hp : ∀ z ∈ B, ‖A z‖ ≤ p z * √(w z))
    (hr : ∀ a ∈ S, ∀ b ∈ S, a-b ∈ R) :
    ((S.card:ℝ) * ‖∑ z ∈ T, A z * f z‖)^2 ≤
      (∑ z ∈ B, p z ^ 2) * (S.card * ∑ j ∈ R, ‖corr T f w (σ j)‖) := by
  let g := fun z => ∑ a ∈ S, f (z+σ a)
  have he : (S.card:ℂ) * (∑ z ∈ T, A z * f z) = ∑ z ∈ B, A z * g z := by
    rw [← nsmul_eq_mul,← sum_const]
    unfold g
    simp_rw [mul_sum]
    rw [sum_comm (s := B)]
    refine sum_congr rfl fun a ha' => ?_
    rw [← move_sum B T (σ a) _ (h a ha') (by intro z hz; simp [hs z hz])]
    simp only [ha a ha']
  have hd : ∑ z ∈ B, w z * ‖g z‖^2 ≤ S.card * ∑ j ∈ R, ‖corr T f w (σ j)‖ := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs,← Complex.norm_real]
    unfold g
    rw [shift_square B T S σ f w h hs hw,← nsmul_eq_mul,← sum_const]
    refine (norm_sum_le _ _).trans (sum_le_sum fun b hb => (norm_sum_le _ _).trans ?_)
    rw [← sum_image (g := fun a => a-b) (f := fun j => ‖corr T f w (σ j)‖)
      (fun _ _ _ _ e => sub_left_injective e)]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
    exact image_subset_iff.mpr fun a ha' => hr a ha' b hb
  have hb : (S.card:ℝ) * ‖∑ z ∈ T, A z * f z‖ ≤
      ∑ z ∈ B, p z * (√(w z)*‖g z‖) := by
    rw [← Complex.norm_natCast,← norm_mul,he]
    refine (norm_sum_le _ _).trans (sum_le_sum fun z hz => ?_)
    rw [norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hp z hz) (norm_nonneg _)
  refine (pow_le_pow_left₀ (by positivity) hb 2).trans
    ((sum_mul_sq_le_sq_mul_sq B p (fun z => √(w z)*‖g z‖)).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  refine le_trans (le_of_eq (sum_congr rfl fun z hz => ?_)) hd
  rw [mul_pow,sq_sqrt (hn z hz)]

end QuadraticTwists.Hilbert.Boxes
