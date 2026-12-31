import Manin.BiquadEmbedding

/-! Example 9.3. Fix one restriction of absolute Galois groups at
each place of ℚ, simultaneously for all pairs of rational radicals. -/
namespace Manin

noncomputable def BiquadCompletion : Option Nat.Primes → Type
  | none => ℝ
  | some p =>
    letI : Fact p.val.Prime := ⟨p.property⟩
    ℚ_[p.val]

noncomputable instance biquadCompletionField (i : Option Nat.Primes) :
    Field (BiquadCompletion i) := by
  cases i with
  | none => exact (inferInstance : Field ℝ)
  | some p =>
    letI : Fact p.val.Prime := ⟨p.property⟩
    exact (inferInstance : Field ℚ_[p.val])

theorem biquadCompletionCharZero (i : Option Nat.Primes) :
    CharZero (BiquadCompletion i) := by
  cases i with
  | none => exact (inferInstance : CharZero ℝ)
  | some p =>
    letI : Fact p.val.Prime := ⟨p.property⟩
    exact (inferInstance : CharZero ℚ_[p.val])

attribute [instance] biquadCompletionCharZero

abbrev BiquadLocalAut (i : Option Nat.Primes) :=
  AlgebraicClosure (BiquadCompletion i) ≃ₐ[BiquadCompletion i] AlgebraicClosure (BiquadCompletion i)

noncomputable def biquadPlaceRestriction (i : Option Nat.Primes) :
    BiquadLocalAut i →* (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :=
  Classical.choose (biquad_local_restriction (BiquadCompletion i))

theorem biquad_place_continuous (i : Option Nat.Primes) :
    Continuous (biquadPlaceRestriction i) :=
  (Classical.choose_spec (biquad_local_restriction (BiquadCompletion i))).1

theorem biquad_place_embedding (i : Option Nat.Primes) :
    ∃ e : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure (BiquadCompletion i),
      ∀ σ x, e (biquadPlaceRestriction i σ x) = σ (e x) :=
  (Classical.choose_spec (biquad_local_restriction (BiquadCompletion i))).2.1

theorem biquad_place_image (m n : ℕ) (i : Option Nat.Primes) (t : BiquadFour) :
    t ∈ biquadPlaces m n i ↔ ∃ σ : BiquadLocalAut i,
      (biquadSigns (biquad_radical_sq ℚ m) (biquad_radical_sq ℚ n)
        (biquadPlaceRestriction i σ)).toAdd = t := by
  have h : biquadPlaces m n i = biquadAt (BiquadCompletion i) m n := by
    cases i <;> rfl
  rw [h]
  unfold biquadAt
  rw [biquad_image_mem,
    ← (Classical.choose_spec (biquad_local_restriction (BiquadCompletion i))).2.2 m n]
  rfl

end Manin
