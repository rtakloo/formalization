import Manin.BiquadSquare
import Mathlib.Data.Real.Sqrt

/-! Example 9.3. The square classes of 2 and 3 are independent at 3.
At every completion of ℚ one of 13, 17, 13*17 is a square. -/

namespace Manin

theorem biquad_three_unit : IsUnit (2 : ℤ_[3]) := by
  by_contra hn
  have h := (biquad_zero_residue _).mpr (PadicInt.not_isUnit_iff.mp hn)
  rw [map_ofNat] at h
  exact (by decide : (2 : ZMod 3) ≠ 0) h

theorem biquad_three_valuations :
    (2 : ℚ_[3]).valuation = 0 ∧ (3 : ℚ_[3]).valuation = 1 ∧
      ((2 : ℚ_[3])*3).valuation = 1 := by
  have h₂ : (2 : ℚ_[3]).valuation = 0 := by
    rw [Padic.valuation_ofNat,padicValNat.eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2),
      Nat.cast_zero]
  have h₃ : (3 : ℚ_[3]).valuation = 1 := by
    simpa only [Nat.cast_ofNat] using (Padic.valuation_p (p := 3))
  refine ⟨h₂,h₃,?_⟩
  rw [Padic.valuation_mul (by norm_num : (2 : ℚ_[3]) ≠ 0)
    (by norm_num : (3 : ℚ_[3]) ≠ 0),h₂,h₃,zero_add]

theorem biquad_three_obstruction :
    ¬ IsSquare (2 : ℚ_[3]) ∧ ¬ IsSquare (3 : ℚ_[3]) ∧
      ¬ IsSquare ((2 : ℚ_[3])*3) := by
  refine ⟨?_,biquad_valuation_one_nonsquare biquad_three_valuations.2.1,
    biquad_valuation_one_nonsquare biquad_three_valuations.2.2⟩
  intro h
  have h' : IsSquare (2 : ZMod 3) := by
    simpa only [Nat.cast_ofNat] using
      (biquad_square_reduce (p := 3) (a := 2) (by simpa only [Nat.cast_ofNat] using h))
  have hc : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hpow := (FiniteField.isSquare_iff hc (by decide : (2 : ZMod 3) ≠ 0)).mp h'
  rw [ZMod.card] at hpow
  exact (by decide : (2 : ZMod 3) ^ (3 / 2 : ℕ) ≠ 1) hpow

theorem biquad_thirteen_residue :
    (2 : ZMod 13) ≠ 0 ∧ ((17 : ℕ) : ZMod 13) ≠ 0 ∧
      ((17 : ℕ) : ZMod 13) = 2 * 2 := by decide

theorem biquad_seventeen_residue :
    (2 : ZMod 17) ≠ 0 ∧ ((13 : ℕ) : ZMod 17) ≠ 0 ∧
      ((13 : ℕ) : ZMod 17) = 8 * 8 := by decide

theorem biquad_square_at_thirteen [Fact (Nat.Prime 13)] :
    IsSquare (17 : ℚ_[13]) := by
  obtain ⟨h₂,ha,hs⟩ := biquad_thirteen_residue
  simpa only [Nat.cast_ofNat] using
    (biquad_square_lift (p := 13) (a := 17) h₂ ha ⟨2,hs⟩)

theorem biquad_square_at_seventeen [Fact (Nat.Prime 17)] :
    IsSquare (13 : ℚ_[17]) := by
  obtain ⟨h₂,ha,hs⟩ := biquad_seventeen_residue
  simpa only [Nat.cast_ofNat] using
    (biquad_square_lift (p := 17) (a := 13) h₂ ha ⟨8,hs⟩)

theorem biquad_square_at_two : IsSquare (17 : ℚ_[2]) := by
  have hp : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
    simpa only [Nat.cast_ofNat] using (PadicInt.norm_p (p := 2))
  have hs : IsSquare (((17 : ℕ) : ℤ_[2]) : ℚ_[2]) := by
    apply biquad_square_hensel (a := 1)
    rw [show (1 : ℤ_[2]) ^ 2 - (17 : ℕ) = -(2 : ℤ_[2]) ^ 4 by norm_num,
      norm_neg,norm_pow,mul_one,hp]
    norm_num
  simpa only [PadicInt.coe_natCast,Nat.cast_ofNat] using hs

theorem biquad_local_square (p : ℕ) [Fact p.Prime] :
    IsSquare (13 : ℚ_[p]) ∨ IsSquare (17 : ℚ_[p]) ∨ IsSquare ((13 : ℚ_[p])*17) := by
  by_cases h₂ : p = 2
  · subst p
    exact Or.inr (Or.inl biquad_square_at_two)
  by_cases h₁₃ : p = 13
  · subst p
    exact Or.inr (Or.inl biquad_square_at_thirteen)
  by_cases h₁₇ : p = 17
  · subst p
    exact Or.inl biquad_square_at_seventeen
  have hn (n : ℕ) (hn : n.Prime) (h : p ≠ n) : (n : ZMod p) ≠ 0 :=
    fun he => h ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hn).mp
      ((CharP.cast_eq_zero_iff (ZMod p) p n).mp he))
  have htwo : (2 : ZMod p) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using hn 2 Nat.prime_two h₂
  simpa only [Nat.cast_ofNat] using
    (biquad_square_units htwo (hn 13 (by decide) h₁₃) (hn 17 (by decide) h₁₇))

theorem biquad_real_squares : IsSquare (13 : ℝ) ∧ IsSquare (17 : ℝ) := by
  exact ⟨⟨Real.sqrt 13,(Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 13)).symm⟩,
    ⟨Real.sqrt 17,(Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 17)).symm⟩⟩

end Manin
