import Manin.BiquadLaw

/-! Example 9.3. The absolute Galois group of the rationals surjects
onto the group of both sign changes for each pair of distinct primes. -/
namespace Manin

noncomputable def biquadRational (m n : ℕ) :
    (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* Multiplicative BiquadFour :=
  biquadSigns (biquad_radical_sq ℚ m) (biquad_radical_sq ℚ n)

theorem biquad_rational_surjective {m n : ℕ} (hm : m.Prime) (hn : n.Prime)
    (hne : m ≠ n) :
    IsLocallyConstant (biquadRational m n) ∧ Function.Surjective (biquadRational m n) := by
  have hx := biquad_radical_sq ℚ m
  have hy := biquad_radical_sq ℚ n
  obtain ⟨hc,hcard⟩ := biquad_image_card hx hy
  have hd : biquadImage hx hy = ⊤ := (biquad_image_top_iff _).mpr
    (hcard.trans (biquad_distinct_primes_degree hm hn hne
      (x := biquadRadical ℚ m) (y := biquadRadical ℚ n)
      (by rw [hx,map_natCast]) (by rw [hy,map_natCast])))
  refine ⟨hc,fun t => ?_⟩
  have ht : t.toAdd ∈ biquadImage hx hy := by rw [hd]; exact AddSubgroup.mem_top _
  exact (biquad_image_mem hx hy t.toAdd).mp ht

end Manin
