import Manin.BiquadPlaces
import Manin.BiquadHTwoRestrict
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Data.Nat.Prime.Defs

/-! Example 9.3. A family of actual sign images indexed by the
real place and rational primes. The two local kernels concern the
integral cochain model before the comparison with the Picard group. -/
namespace Manin
open scoped Classical

noncomputable def biquadRadical (F : Type) [Field F] (a : F) : AlgebraicClosure F :=
  (IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) a) zero_lt_two).choose

theorem biquad_radical_sq (F : Type) [Field F] (a : F) :
    biquadRadical F a ^ 2 = algebraMap F (AlgebraicClosure F) a :=
  (IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) a) zero_lt_two).choose_spec

noncomputable def biquadAt (F : Type) [Field F] (m n : ℕ) : AddSubgroup BiquadFour :=
  biquadImage (biquad_radical_sq F m) (biquad_radical_sq F n)

noncomputable def biquadPlaces (m n : ℕ) : Option Nat.Primes → AddSubgroup BiquadFour
  | none => biquadAt ℝ m n
  | some p =>
    letI : Fact p.val.Prime := ⟨p.property⟩
    biquadAt ℚ_[p.val] m n

theorem biquad_places_first : ∃ i, biquadPlaces 2 3 i = ⊤ := by
  refine ⟨some ⟨3,by decide⟩,?_⟩
  change biquadAt ℚ_[3] 2 3 = ⊤
  unfold biquadAt
  simpa only [Nat.cast_ofNat] using
    (biquad_three_image (biquad_radical_sq ℚ_[3] 2) (biquad_radical_sq ℚ_[3] 3)).2

theorem biquad_places_second : ∀ i, biquadPlaces 13 17 i ≠ ⊤ := by
  rintro (_|p)
  · change biquadAt ℝ 13 17 ≠ ⊤
    unfold biquadAt
    simpa only [Nat.cast_ofNat] using
      (biquad_real_image (biquad_radical_sq ℝ 13) (biquad_radical_sq ℝ 17)).2
  · letI : Fact p.val.Prime := ⟨p.property⟩
    change biquadAt ℚ_[p.val] 13 17 ≠ ⊤
    unfold biquadAt
    simpa only [Nat.cast_ofNat] using
      (biquad_finite_image p.val (biquad_radical_sq ℚ_[p.val] 13)
        (biquad_radical_sq ℚ_[p.val] 17)).2

theorem biquad_arithmetic_kernels :
    Nat.card (biquadHTwoLocalKernel (biquadPlaces 2 3)) = 1 ∧
    Nat.card (biquadHTwoLocalKernel (biquadPlaces 13 17)) = 2 := by
  rw [biquad_h_two_kernel_card,biquad_h_two_kernel_card,if_pos biquad_places_first,
    if_neg (not_exists.mpr biquad_places_second)]
  exact ⟨rfl,rfl⟩

end Manin
