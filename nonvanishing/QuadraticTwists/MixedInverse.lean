import QuadraticTwists.MixedEntry

/-! # Uniform inversion of the two shift differences

The cutoff at least halves at each step. The cost of inversion will
be applied only to the difference at one prime. -/

noncomputable section
namespace QuadraticTwists.MixedSeries
open Real

def Vanishes (f : Plane) : Prop := ∀ x y, x < 1 ∨ y < 1 → f x y = 0

variable {p e A X : ℝ} {f g : Plane}

theorem Vanishes.sub (hf : Vanishes f) (hg : Vanishes g) : Vanishes (f-g) :=
  fun x y h => by simp [hf x y h,hg x y h]

theorem Vanishes.smul (c : ℝ) (hf : Vanishes f) : Vanishes (c • f) :=
  fun x y h => by simp [hf x y h]

theorem Vanishes.swap (hf : Vanishes f) : Vanishes (fun x y => f y x) :=
  fun x y h => hf y x h.symm

theorem Vanishes.dv' (hf : Vanishes f) (hp : 2 ≤ p) (c : ℝ) : Vanishes (dv p c f) := by
  intro x y h
  have hy : x < 1 ∨ y/p < 1 := h.imp_right fun h =>
    (div_lt_one (by linarith : 0 < p)).mpr (by linarith)
  rw [dv,hf x y h,hf x _ hy,mul_zero,sub_zero]

theorem controlled_swap (hf : Controlled X A f) :
    Controlled X A (fun x y => f y x) := by
  intro a b ha hb
  exact (hf b a hb ha).trans_eq (by ring)

theorem controlled_mono {B : ℝ} (hf : Controlled X A f) (hab : A ≤ B) :
    Controlled X B f := by
  intro a b ha hb
  have h₁ := log_nonneg ha
  have h₂ := log_nonneg hb
  exact (hf a b ha hb).trans (mul_le_mul_of_nonneg_right hab (by positivity))

theorem controlled_add {B : ℝ} (hf : Controlled X A f) (hg : Controlled X B g) :
    Controlled X (A+B) (f+g) := by
  intro a b ha hb
  rw [Pi.add_apply, Pi.add_apply, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf _ _ ha hb) (hg _ _ ha hb))

theorem controlled_smul (c : ℝ) (hf : Controlled X A f) :
    Controlled X (|c| * A) (c • f) := by
  intro a b ha hb
  simp only [Pi.smul_apply,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf _ _ ha hb) (abs_nonneg _)

theorem undo_u (hp : 2 ≤ p) (he : |e| ≤ 1) (hA : 0 ≤ A) (hv : Vanishes f)
    (h : Controlled X A (du p (e/p) f)) : Controlled X (12*A) f := by
  have hp' : 0 < p := by linarith
  have hr : 1 ≤ p := by linarith
  have aux (n : ℕ) (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : X/a < (n:ℝ)+1) :
      |f (X/a) (X/b)| ≤ 3*A*(4+log a+log b) := by
    induction n generalizing a with
    | zero =>
      have h₁ := log_nonneg ha
      have h₂ := log_nonneg hb
      rw [hv _ _ (Or.inl (by simpa using hn)), abs_zero]
      positivity
    | succ n ih =>
      have ha₀ : 0 < a := by linarith
      have hap : 1 ≤ a*p := one_le_mul_of_one_le_of_one_le ha hr
      have hi := ih (a*p) hap (by
        rw [← div_div]
        apply (div_lt_iff₀ hp').mpr
        push_cast at hn
        nlinarith [show 0 ≤ (n:ℝ) by positivity])
      have hh := h a b ha hb
      rw [du,div_div] at hh
      have h₀ : |f (X/a) (X/b)| ≤ |f (X/a) (X/b) - e/p*f (X/(a*p)) (X/b)| +
          |e/p*f (X/(a*p)) (X/b)| := by
        simpa only [sub_zero] using abs_sub_le (f (X/a) (X/b)) (e/p*f (X/(a*p)) (X/b)) 0
      have hm := mul_le_mul (div_le_div_of_nonneg_right he hp'.le) hi
        (abs_nonneg _) (by positivity)
      rw [show |e| / p = |e/p| by rw [abs_div,abs_of_pos hp'], ← abs_mul] at hm
      refine (h₀.trans (add_le_add hh hm)).trans ?_
      rw [log_mul ha₀.ne' hp'.ne']
      have h₁ := log_nonneg ha
      have h₂ := log_nonneg hb
      have hx : 3*(4+log a+log p+log b) ≤ p * (2*(4+log a+log b)) := by
        nlinarith [Real.log_le_sub_one_of_pos hp',mul_nonneg (sub_nonneg.mpr hp)
          (add_nonneg h₁ h₂)]
      field_simp
      apply (div_le_iff₀ hp').mpr
      nlinarith [mul_le_mul_of_nonneg_left hx hA,mul_nonneg hA hp'.le]
  intro a b ha hb
  obtain ⟨n,hn⟩ := exists_nat_gt (X/a)
  exact (aux n a b ha hb (by linarith)).trans (by
    nlinarith [log_nonneg ha,log_nonneg hb])

theorem undo_den (hp : 2 ≤ p) (he : |e| ≤ 1) (hA : 0 ≤ A) (hv : Vanishes f)
    (h : Controlled X A (den p e f)) : Controlled X (144*A) f := by
  have ht := undo_u hp he hA (hv.dv' hp (e/p)) h
  have hu := undo_u hp he (by positivity : 0 ≤ 12*A) hv.swap (controlled_swap ht)
  simpa only [show 12*(12*A) = 144*A by ring] using controlled_swap hu

end QuadraticTwists.MixedSeries
