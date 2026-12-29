import HilbertWWDivisor
import HilbertMixedLoss

/-! §25. Control the cost of two per place uniformly by the product of norms. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real IsDedekindDomain
open scoped Classical
variable {F : Type} [Field F] [NumberField F]

def mixedRadical (T : Finset (FinitePlace F)) : ℝ :=
  ∏ w ∈ T, (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)

theorem mixed_radical_bound {e : ℝ} (he : 0 < e) (T : Finset (FinitePlace F)) :
    (2:ℝ)^T.card ≤ divisorCost F e * (mixedRadical T)^e := by
  let Q := fun w : FinitePlace F => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
  let B := T.filter fun w => Q w ≤ (2:ℝ)^(1/e)
  have ha : B.card ≤ Fintype.card (Places (F:=F) ∅ ((2:ℝ)^(1/e))) := by
    let f : B → Places (F:=F) ∅ ((2:ℝ)^(1/e)) := fun w =>
      ⟨w.val.maximalIdeal.asIdeal,w.val.maximalIdeal.ne_bot,w.val.maximalIdeal.isPrime,
        by simp,(mem_filter.mp w.property).2⟩
    have hi : Function.Injective f := by
      intro a b h
      apply Subtype.ext
      apply FinitePlace.maximalIdeal_injective
      exact HeightOneSpectrum.ext (congrArg (fun q => q.val) h)
    simpa using Fintype.card_le_of_injective f hi
  have hl (w : FinitePlace F) :
      2 ≤ (if Q w ≤ (2:ℝ)^(1/e) then lossBase e else 1) * (Q w)^e := by
    have hq : 2 ≤ Q w := by
      unfold Q
      exact_mod_cast (show 2 ≤ Ideal.absNorm w.maximalIdeal.asIdeal from
        NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
    simpa [one_add_one_eq_two] using divisor_local he hq 1
  rw [← prod_const]
  refine (prod_le_prod (fun _ _ => by norm_num) (fun w _ => hl w)).trans ?_
  unfold mixedRadical
  rw [prod_mul_distrib,← prod_filter,prod_const,
    finset_prod_rpow _ _ (fun _ _ => by positivity)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_max_left _ _) ha)
    (rpow_nonneg (prod_nonneg fun _ _ => by unfold Q; positivity) _)

end QuadraticTwists.Hilbert.Hecke
