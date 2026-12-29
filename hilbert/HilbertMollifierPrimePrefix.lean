import HilbertMollifierMarkedEstimate

/-! §28, lines 6483–6485 and 6556–6569. The unrestricted Mertens input
for Y ≥ 2 is the first estimate of Garcia and Lee, arXiv:2007.10313,
Theorem 1 (A1), (A2) for degree at least two. Degree one needs the
classical first Mertens theorem separately. Both are explicit inputs
here. The harmonic estimate for the actual excluded set remains open. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real QuadraticTwists.Squarefree
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))} {X : ℝ}

theorem prime_exclusion (hS : S.Finite) (Y : ℝ) :
    |idealPrimePrefix S Y - idealPrimePrefix (F:=F) ∅ Y| ≤ (hS.toFinset.card : ℝ) := by
  let T := univ.filter (fun q : Places (F:=F) ∅ Y => q.val ∈ S)
  have hcard : T.card ≤ hS.toFinset.card := by
    refine card_le_card_of_injOn (fun q => q.val) ?_ ?_
    · intro q hq
      exact hS.mem_toFinset.mpr (mem_filter.mp hq).2
    · exact fun _ _ _ _ he => Subtype.ext he
  have he : idealPrimePrefix S Y =
      ∑ j ∈ univ.filter (fun q : Places (F:=F) ∅ Y => q.val ∉ S),
        log (normP j) / normP j := by
    unfold idealPrimePrefix
    refine sum_bij (fun j _ => (⟨j.val,j.property.1,j.property.2.1,
      by simp,j.property.2.2.2⟩ : Places (F:=F) ∅ Y)) ?_ ?_ ?_ ?_
    · intro j _
      exact mem_filter.mpr ⟨mem_univ _,j.property.2.2.1⟩
    · intro i _ j _ h
      exact Subtype.ext (congrArg (fun q : Places (F:=F) ∅ Y => q.val) h)
    · intro j hj
      exact ⟨⟨j.val,j.property.1,j.property.2.1,(mem_filter.mp hj).2,j.property.2.2.2⟩,
        mem_univ _,rfl⟩
    · intro j _
      rfl
  have ht : (∑ j ∈ T, log (normP j) / normP j) + idealPrimePrefix S Y =
      idealPrimePrefix (F:=F) ∅ Y := by
    rw [he]
    exact sum_filter_add_sum_filter_not _ (fun q : Places (F:=F) ∅ Y => q.val ∈ S) (fun q => log (normP q) / normP q)
  rw [abs_sub_comm,← ht,add_sub_cancel_right]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ T, (1:ℝ) := by
      refine sum_le_sum fun j _ => ?_
      have hp : 1 ≤ normP j := by linarith [normP_lower j]
      have hpos : 0 < normP j := by linarith
      rw [abs_of_nonneg (div_nonneg (log_nonneg hp) hpos.le),div_le_iff₀ hpos]
      linarith [log_le_sub_one_of_pos hpos]
    _ ≤ _ := by simpa using (Nat.cast_le (α:=ℝ)).mpr hcard

theorem prime_prefix_uniform (hS : S.Finite) {M : ℝ}
    (hm : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - log Y| ≤ M)
    (Y : ℝ) (hy : 1 ≤ Y) :
    |idealPrimePrefix S Y - log Y| ≤ max M (log 2) + hS.toFinset.card := by
  have h : |idealPrimePrefix (F:=F) ∅ Y - log Y| ≤ max M (log 2) := by
    by_cases h2 : 2 ≤ Y
    · exact (hm Y h2).trans (le_max_left _ _)
    have hz : idealPrimePrefix (F:=F) ∅ Y = 0 := by
      refine sum_eq_zero fun q _ => ?_
      exact False.elim (h2 ((normP_lower q).trans q.property.2.2.2))
    rw [hz,zero_sub,abs_neg,abs_of_nonneg (log_nonneg hy)]
    exact (log_le_log (by linarith) (le_of_not_ge h2)).trans (le_max_right _ _)
  rw [add_comm]
  exact (abs_sub_le _ (idealPrimePrefix (F:=F) ∅ Y) _).trans (add_le_add (prime_exclusion hS Y) h)

theorem sharpIdeal_estimate (hS : S.Finite) (C : ℝ) {κ E M : ℝ} (hx : 1 ≤ X) (hk : 0 ≤ κ)
    (hh : ∀ Y, 1 ≤ Y → Y ≤ X → |idealHarmonic S Y - κ * log Y| ≤ E)
    (hm : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - log Y| ≤ M) :
    let B := max M (log 2) + hS.toFinset.card
    |(∑ a ∈ eligible S X, ∑ b ∈ eligible S X,
      sharpIdealX S X a * sharpIdealX S X b * signedIdealEntry S X C a b) -
      (C * idealHarmonic S X + κ * (log X)^2)| ≤
      8 * (κ * log X + E) * (B + 1) + 2 * E * (log X + B) + κ * (2 * B * log X) := by
  intro B
  rw [sharpIdeal_contraction,idealHarmonic,add_sub_add_left_eq_sub]
  simp_rw [← ideal_marked_slice]
  exact marked_estimate S hx hk hh (fun Y hy _ => prime_prefix_uniform hS hm Y hy)

end QuadraticTwists.Hilbert.Hecke
