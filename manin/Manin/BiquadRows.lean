import Manin.BiquadComparison
import Manin.BiquadEmbeddingPlaces
import Manin.BiquadRational

/-! Example 9.3. The continuous Galois calculation for the two
specified pairs of rational primes. The boundary sequence is still
an explicit geometric parameter. -/
namespace Manin
open scoped Classical

variable {S P : Type*} [MulAction (Multiplicative BiquadFour) S] [AddCommGroup P]
    [NoZeroSMulDivisors ℤ P] (D : BiquadSequence S P)

theorem biquad_rational_rows {m n : ℕ} (hm : m.Prime) (hn : n.Prime) (hmn : m ≠ n) :
    Nat.card (Quotient (biquadContinuousClasses D (biquadRational m n))) = 2 ∧
    Nat.card (biquadGaloisKernel (biquadRational m n) D) = 2 ∧
    Nat.card (biquadVanishing (biquadRational m n) D biquadPlaceRestriction
      biquad_place_continuous) = if ∃ i, biquadPlaces m n i = ⊤ then 1 else 2 := by
  obtain ⟨hq,hs⟩ := biquad_rational_surjective hm hn hmn
  exact ⟨(Nat.card_congr (biquadDescent D (biquadRational m n) hs hq)).symm.trans
    (biquad_picard_two D),biquad_global_kernel_two (biquadRational m n) hq hs D,
    biquad_vanishing_card (biquadRational m n) hq hs D biquadPlaceRestriction
      biquad_place_continuous (biquadPlaces m n) (biquad_place_image m n)⟩

theorem biquad_global_rows :
    Nat.card (biquadVanishing (biquadRational 2 3) D biquadPlaceRestriction
      biquad_place_continuous) = 1 ∧
    Nat.card (biquadVanishing (biquadRational 13 17) D biquadPlaceRestriction
      biquad_place_continuous) = 2 := by
  have h := (biquad_rational_rows D (m := 2) (n := 3) (by decide) (by decide) (by decide)).2.2
  have k := (biquad_rational_rows D (m := 13) (n := 17) (by decide) (by decide) (by decide)).2.2
  rw [if_pos biquad_places_first] at h
  rw [if_neg (not_exists.mpr biquad_places_second)] at k
  exact ⟨h,k⟩

end Manin
