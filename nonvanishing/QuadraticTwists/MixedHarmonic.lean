import QuadraticTwists.MixedSeries
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! # Harmonic estimate with a real cutoff for §12 -/
noncomputable section
namespace QuadraticTwists.MixedSeries
open Finset Real

theorem harmonic_floor (x : ℝ) : harmonic x = (_root_.harmonic ⌊x⌋₊ : ℝ) := by
  rw [harmonic,cut,← Nat.Ico_succ_right,sum_Ico_eq_sum_range,_root_.harmonic]
  simp [Rat.cast_sum,one_div,add_comm]

/-- Compare the lower Euler–Mascheroni sequence at n = ⌊x⌋ with the
upper sequence at n + 1. Using adjacent indices gives the constant one. -/
theorem harmonic_euler : HarmonicBound Real.eulerMascheroniConstant 1 := by
  intro x hx
  rw [harmonic_floor,abs_le]
  let n := ⌊x⌋₊
  have hpos := zero_lt_one.trans_le hx
  have hfloor : (n:ℝ) ≤ x := Nat.floor_le hpos.le
  have hceil : x < (n:ℝ) + 1 := Nat.lt_floor_add_one x
  constructor
  · have hu := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' (n+1)
    rw [Real.eulerMascheroniSeq',if_neg (Nat.succ_ne_zero _),harmonic_succ,
      Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,Nat.cast_add_one,← one_div] at hu
    have h₁ := Real.log_le_log hpos hceil.le
    have h₂ := one_div_le_one_div_of_le hpos hceil.le
    linarith only [hu,h₁,h₂]
  · have hl := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
    rw [Real.eulerMascheroniSeq] at hl
    have ht := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < (n:ℝ)+1) hpos)
    rw [Real.log_div (by positivity) hpos.ne',add_div] at ht
    have he := (div_le_one hpos).mpr hfloor
    linarith only [hl,ht,he]

theorem harmonic_exists : ∃ γ C : ℝ, HarmonicBound γ C :=
  ⟨Real.eulerMascheroniConstant,1,harmonic_euler⟩

end QuadraticTwists.MixedSeries
