import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Amplitude bound of Lemma 4.1 by the gamma recurrence -/
noncomputable section
namespace QuadraticTwists.ClassicalFour
open Real

def amplitude (k : ℕ) :=
  2 * √π * (-1:ℝ)^(k/2) * Real.Gamma ((k:ℝ)/2) / Real.Gamma (((k:ℝ)+1)/2)

def gammaRatio (n : ℝ) := √n * Real.Gamma n / Real.Gamma (n+1/2)

theorem ratio_pos {x : ℝ} (hx : 0 < x) : 0 < gammaRatio x :=
  div_pos (mul_pos (by positivity) (Gamma_pos_of_pos hx)) (Gamma_pos_of_pos (by positivity))

theorem ratio_step {x : ℝ} (hx : 0 < x) : gammaRatio (x+1) ≤ gammaRatio x := by
  have hf : 0 < x+1/2 := by positivity
  have h : √(x+1)*x ≤ √x*(x+1/2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt hx.le,sq_sqrt (by positivity)]
    linarith
  rw [gammaRatio, gammaRatio,show x+1+1/2=x+1/2+1 by ring,Gamma_add_one hx.ne',Gamma_add_one hf.ne']
  have he : 0 < Real.Gamma (x+1/2) := Gamma_pos_of_pos hf
  rw [div_le_div_iff₀ (by positivity) he]
  linarith only [mul_le_mul_of_nonneg_right h
    (mul_nonneg (Gamma_pos_of_pos hx).le he.le)]

theorem amplitude_bound {k : ℕ} (hk : 0 < k) (hev : Even k) :
    |amplitude k| ≤ 4 * √π * gammaRatio 1 / √(2*(k:ℝ)) := by
  obtain ⟨n, rfl⟩ := hev
  have hn : 1 ≤ n := by omega
  have ht : gammaRatio n ≤ gammaRatio 1 := by
    clear hk
    induction n,hn using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Nat.cast_succ]
      exact (ratio_step (by exact_mod_cast hm)).trans ih
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp := Real.pi_pos
  have hg := Gamma_pos_of_pos hn'
  have hh := Gamma_pos_of_pos (show 0 < (n:ℝ) + 1/2 by positivity)
  have he : √(2*(((n+n:ℕ):ℝ))) = 2 * √(n:ℝ) := by
    rw [Nat.cast_add,show 2*((n:ℝ)+n)=2^2*(n:ℝ) by ring,sqrt_mul (by positivity),
      sqrt_sq (by norm_num)]
  rw [he,le_div_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (show 0 ≤ 4*√π by positivity))
  rw [amplitude,Nat.cast_add,show ((n:ℝ)+n)/2 = (n:ℝ) by ring,
    show ((n:ℝ)+n+1)/2 = (n:ℝ)+1/2 by ring,abs_div,abs_mul,abs_mul,abs_pow,
    abs_neg,abs_one,one_pow,mul_one,abs_of_pos (show 0 < 2*√π by positivity),
    abs_of_pos hg,abs_of_pos hh,gammaRatio]
  exact le_of_eq (by ring)

end QuadraticTwists.ClassicalFour
