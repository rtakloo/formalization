import HilbertMixedWeylProfile

/-! §23. Translation permutes the integer shells, so the three
terms of the Weyl profile cost at most four times the table mass. -/
namespace QuadraticTwists.Hilbert.Hecke

theorem mixed_weyl_mass {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {h : X} {c : ℕ} (T : NewvectorTable X h c) (hq : 1 < T.q)
    (unram : c = 0 → ∃ α β : ℂ, ‖α‖ = 1 ∧ α*β = 1 ∧
      T.b = (α+β) * (Real.sqrt T.q:ℂ)⁻¹)
    (special : c = 1 → T.b^2 = ((T.q:ℂ)⁻¹)^2) (ε : ℂ) (he : ε^2 = 1) (U : ℂ) :
    (Summable fun k => ‖mixedWeylSequence T ε U k‖) ∧
    (∑' k, ‖mixedWeylSequence T ε U k‖) ≤ 4 * mixedDecayMass T.q * ‖U‖ := by
  obtain ⟨hs,hb,h1,h2⟩ := mixed_table_mass T hq unram special
  have hε : ‖ε‖ = 1 := by rcases sq_eq_one_iff.mp he with h|h <;> simp [h]
  let f := fun (j : ℕ) (k : ℤ) => ‖T.a (k+↑(c+j)) * U‖
  let A := (∑' k, ‖T.a k‖) * ‖U‖
  have hf (j : ℕ) : HasSum (f j) A := by
    simp only [f,norm_mul]
    exact ((Equiv.addRight ((c+j:ℕ):ℤ)).hasSum_iff.mpr hs.hasSum).mul_right _
  have hg : HasSum (fun k => f 0 k + 2 * f 1 k + f 2 k) (A + 2 * A + A) :=
    ((hf 0).add ((hf 1).mul_left 2)).add (hf 2)
  have hm (k : ℤ) : ‖mixedWeylSequence T ε U k‖ ≤ f 0 k + 2 * f 1 k + f 2 k := by
    rw [mixedWeylSequence,norm_mul,hε,one_mul]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
    · rw [norm_mul (oldFirst T)]
      exact add_le_add_left (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) _
    rw [norm_mul (oldSecond T)]
    exact mul_le_of_le_one_left (norm_nonneg _) h2
  have hi := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hm hg.summable
  refine ⟨hi,(hi.tsum_le_tsum hm hg.summable).trans ?_⟩
  rw [hg.tsum_eq]
  calc
    _ = 4 * (∑' k, ‖T.a k‖) * ‖U‖ := by unfold A; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) (norm_nonneg _)

end QuadraticTwists.Hilbert.Hecke
