import QuadraticTwists.MixedInverse
import QuadraticTwists.MixedDefect
import QuadraticTwists.MixedSieve
import QuadraticTwists.MixedEndpoint

/-! # Replacing a single Euler factor at two real cutoffs

For an excluded prime, multiplication of the main term by 'scale'
accounts for the missing local mass. All other replacements fix
constants, so only the error is propagated. -/
noncomputable section
namespace QuadraticTwists.MixedSeries
open Real Finset Arithmetic Arithmetic.MixedCharacter

variable {p e X A c : ℝ} {f g : Plane}

theorem den_sub (p e : ℝ) (f g : Plane) :
    den p e (f-g) = den p e f - den p e g := by
  funext x y
  simp only [den,du,dv,dw,Pi.sub_apply]
  ring

theorem num_sub (p e : ℝ) (f g : Plane) :
    num p e (f-g) = num p e f - num p e g := by
  funext x y
  simp only [num,du,dv,dw,Pi.sub_apply]
  ring

theorem patch_sub (p e : ℝ) (f g : Plane) :
    patch p e (f-g) = patch p e f - patch p e g := by
  funext x y
  simp only [patch,du,dv,dw,Pi.sub_apply]
  ring

theorem den_scale (p e u : ℝ) (f : Plane) :
    den p e (u • f) = u • den p e f := by
  funext x y
  simp only [den,du,dv,Pi.smul_apply,smul_eq_mul]
  ring

theorem replace_step (hp : 2 ≤ p) (he : |e| ≤ 1) (hA : 0 ≤ A)
    (hf : Vanishes f) (hg : Vanishes g) (h : den p e g = patch p e (num p e f))
    (hc : Controlled X A (f - fun _ _ => c)) :
    Controlled X (A * (1 + 144 * (1000/p^2) * (1+log p))) (g - fun _ _ => c) := by
  have ht := patch_bound hp he hA hc
  rw [num_sub,patch_sub,den_sub,patch_constant hp he,← h,
    sub_sub_sub_cancel_right,← den_sub] at ht
  have hl := log_nonneg (by linarith : 1 ≤ p)
  have hu := undo_den hp he (by positivity) (hg.sub hf) ht
  have hr := controlled_add hu hc
  rw [sub_add_sub_cancel] at hr
  exact controlled_mono hr (by apply le_of_eq; ring)

theorem omit_step (hp : 2 ≤ p) (he : |e| ≤ 1) (hA : 0 ≤ A)
    (hf : Vanishes f) (hg : Vanishes g) (h : num p e f = den p e g)
    (hc : Controlled X A (f - fun _ _ => c)) :
    Controlled X (A * (|scale p e| + 144000*(1+log p))) (g - fun _ _ => scale p e*c) := by
  have ht := exclude_bound hp he hA hc
  rw [num_sub,den_sub,smul_sub,exclude_constant hp he,h,
    sub_sub_sub_cancel_right,← den_scale,← den_sub] at ht
  have hl := log_nonneg (by linarith : 1 ≤ p)
  have hu := undo_den hp he (by positivity) (hg.sub (hf.smul _)) ht
  have hr := controlled_add hu (controlled_smul (scale p e) hc)
  rw [smul_sub,sub_add_sub_cancel] at hr
  exact controlled_mono hr (by apply le_of_eq; ring)

theorem vanish_rect (m ψ : ℕ → ℝ) (S : Finset ℕ) : Vanishes (rect m ψ S) := by
  rintro x y (hx|hy)
  · simp [rect,empty_cut hx]
  · simp [rect,empty_cut hy]

theorem vanish_evolve (ψ : ℕ → ℝ) (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p)
    (hv : Vanishes f) : Vanishes (evolve ψ S f) := by
  have h := vol_ge_one hs
  intro x y hxy
  apply sum_eq_zero
  intro m _
  apply sum_eq_zero
  intro n _
  rw [hv _ _ (hxy.imp (fun hx => (div_lt_one (by linarith [h m] : 0 < vol S m)).mpr
    (hx.trans_le (h m))) (fun hy => (div_lt_one (by linarith [h n] : 0 < vol S n)).mpr
    (hy.trans_le (h n)))),mul_zero]

theorem num_patch (p e q t : ℝ) (f : Plane) :
    num p e (patch q t f) = patch q t (num p e f) := by
  funext x y
  simp only [num,du,dv,dw,patch,div_div,mul_comm p q,mul_comm (p*q) q,
    mul_assoc,mul_left_comm p q]
  ring

theorem den_patch (p e q t : ℝ) (f : Plane) :
    den p e (patch q t f) = patch q t (den p e f) := by
  funext x y
  simp only [den,du,dv,patch,div_div,mul_comm p q]
  ring

theorem num_evolve (p e : ℝ) (ψ : ℕ → ℝ) (S : Finset ℕ) (f : Plane) :
    num p e (evolve ψ S f) = evolve ψ S (num p e f) := by
  induction S using Finset.induction_on with
  | empty => rw [evolve_empty,evolve_empty]
  | @insert q T hq ih => rw [evolve_insert _ _ hq,num_patch,ih,evolve_insert _ _ hq]

theorem den_evolve (p e : ℝ) (ψ : ℕ → ℝ) (S : Finset ℕ) (f : Plane) :
    den p e (evolve ψ S f) = evolve ψ S (den p e f) := by
  induction S using Finset.induction_on with
  | empty => rw [evolve_empty,evolve_empty]
  | @insert q T hq ih => rw [evolve_insert _ _ hq,den_patch,ih,evolve_insert _ _ hq]

def state (R : Pair) (P S : Finset ℕ) :=
  evolve (MixedDiagonal.ψ R) S (rect (signed R) (MixedDiagonal.ψ R) (P ∪ S))

theorem state_step (R : Pair) (P S : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : ∀ p ∈ S, Nat.Prime p)
    {q : ℕ} (hq : Nat.Prime q) (ho : q ∉ S) (hi : q ∉ P) :
    den q (MixedDiagonal.ψ R q) (state R P (insert q S)) =
      patch q (MixedDiagonal.ψ R q) (num q (MixedDiagonal.ψ R q) (state R P S)) := by
  have h : ∀ p ∈ P ∪ S, Nat.Prime p :=
    fun p h => (mem_union.mp h).elim (hp p) (hs p)
  rw [state, state, union_insert, evolve_insert _ _ ho, den_patch, den_evolve,
    ← sieve_step R _ h hq (by simp [ho,hi]), num_evolve]

end QuadraticTwists.MixedSeries
