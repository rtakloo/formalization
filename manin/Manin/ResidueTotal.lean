import Manin.ResidueCounts

/-! §3, Lemma 3.2. Summing estimates for all Frobenius values
recovers the untwisted point count with no increase in the error. -/

namespace Manin

open MeasureTheory

variable {A : Type} {T : Finset A} {θ : A → ℂ} {a Q : ℂ} {δ : ℝ}

/-- The fibers over the monodromy group partition the points of the branch.
After division by the number of lifts the total error is at most δ / m. -/
theorem norm_frobenius_total_of_lifts {H : Type*} [CommGroup H] [Fintype H] [DecidableEq H]
    (T : Finset A) (c : A → H) {k m : ℕ} (hk : k = m * Fintype.card H) (hm : 0 < m)
    (hc : ∀ h, ‖(k : ℂ) * ((T.filter fun x => c x = h).card : ℂ) - (m : ℂ) * Q‖ ≤ δ) :
    ‖(T.card : ℂ) - Q‖ ≤ δ / (m : ℝ) := by
  have hp : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hT : (T.card : ℂ) = ∑ h, ((T.filter fun x => c x = h).card : ℂ) := by
    simpa using sum_frobenius_eq_fibers T c 1 1
  have hQ : (∑ _ : H, Q / (Fintype.card H : ℂ)) = Q := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hp]
  have he := frobenius_fiber_bound_of_lifts (N := fun h =>
    ((T.filter fun x => c x = h).card : ℂ)) hk hm hc
  rw [hT, ← hQ, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : H, δ / (k : ℝ) := Finset.sum_le_sum fun h _ => he h
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk, Nat.cast_mul, ← div_div,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := H)))]

theorem residueCount_one (hδ : 0 ≤ δ) (h : ResidueCount T θ a Q δ) :
    ResidueCount T (fun _ => 1) 1 Q δ := by
  refine Or.inl ⟨fun _ _ => rfl, ?_⟩
  rcases h with ⟨_,hc⟩ | ⟨_,H,hg,hf,hd,c,ψ,z,k,m,_,_,hk,hm,_,hc⟩
  · exact hc
  · exact (norm_frobenius_total_of_lifts T c hk hm hc).trans
      (div_le_self hδ (by exact_mod_cast hm : (1 : ℝ) ≤ m))

theorem branchLifts_one {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {χ : Y → ℂ} {C : Set Y} {q L : ℝ} {n : ℕ} (hδ : 0 ≤ δ)
    (h : BranchLifts μ C χ q L n a δ) : BranchLifts μ C (fun _ => 1) q L n 1 δ := by
  obtain ⟨A,U,hf,T,D,P,e,θ,hq,hC,hD,hd,hparts,hm,he,hM,_,hc⟩ := h
  exact ⟨A,U,hf,T,D,P,e,fun _ => 1,hq,hC,hD,hd,hparts,hm,he,hM,
    fun _ _ _ _ => rfl,residueCount_one hδ hc⟩

end Manin
