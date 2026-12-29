import HilbertIdealIndex

/-! §25 WW10. A uniform divisor loss over good prime ideals.
Only primes of norm below 2^(1/e) contribute to the constant. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real
open scoped Classical

def lossBase (e : ℝ) := max 1 (((2:ℝ)^e-1)⁻¹)

theorem divisor_local {e q : ℝ} (he : 0 < e) (hq : 2 ≤ q) (r : ℕ) :
    (r:ℝ)+1 ≤ (if q ≤ (2:ℝ)^(1/e) then lossBase e else 1) * (q^r)^e := by
  have hp : 0 < q := by linarith
  have ht := one_lt_rpow (by norm_num : (1:ℝ) < 2) he
  have hm := rpow_le_rpow (by norm_num : (0:ℝ) ≤ 2) hq he.le
  have h := one_add_mul_sub_le_pow (by linarith : -1 ≤ q^e) r
  rw [← rpow_natCast_mul hp.le,mul_comm (r:ℝ),rpow_mul_natCast hp.le]
  split
  · have hb : 1 ≤ lossBase e := le_max_left _ _
    have h1 : 1 ≤ lossBase e * (q^e-1) := by
      rw [← div_le_iff₀ (by linarith : 0 < q^e-1),one_div]
      apply le_trans _ (le_max_right _ _)
      simpa only [one_div] using one_div_le_one_div_of_le (by linarith : 0 < (2:ℝ)^e-1) (sub_le_sub_right hm 1)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ lossBase e))
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) r)]
  · next hn =>
    have hq' := rpow_le_rpow (by positivity : 0 ≤ (2:ℝ)^(1/e)) (le_of_not_ge hn) he.le
    rw [← rpow_mul (by norm_num),one_div,inv_mul_cancel₀ he.ne',rpow_one] at hq'
    rw [one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg (α:=ℝ) r)]

variable {F : Type} [Field F] [NumberField F]

def divisorCost (F : Type) [Field F] [NumberField F] (e : ℝ) :=
  lossBase e ^ Fintype.card (Places (F:=F) ∅ ((2:ℝ)^(1/e)))

theorem divisor_global {S : Set (Ideal (𝓞 F))} {K e : ℝ} (he : 0 < e)
    (r : Places S K → ℕ) :
    (∏ q, ((r q:ℝ)+1)) ≤ divisorCost F e * (Ideal.absNorm (idealIndex r):ℝ)^e := by
  let T := univ.filter fun q : Places S K => normP q ≤ (2:ℝ)^(1/e)
  have ha : T.card ≤ Fintype.card (Places (F:=F) ∅ ((2:ℝ)^(1/e))) := by
    let f : T → Places (F:=F) ∅ ((2:ℝ)^(1/e)) := fun q =>
      ⟨q.val.val,q.val.property.1,q.val.property.2.1,by simp,(mem_filter.mp q.property).2⟩
    simpa using Fintype.card_le_of_injective f (fun a b h => Subtype.ext
      (Subtype.ext (congrArg (fun q : Places (F:=F) ∅ ((2:ℝ)^(1/e)) => q.val) h)))
  refine (prod_le_prod (fun _ _ => by positivity)
    (fun q _ => divisor_local he (normP_lower q) (r q))).trans ?_
  rw [prod_mul_distrib,← prod_filter,prod_const,norm_index,size,
    finset_prod_rpow _ _ (fun q _ => by unfold normP; positivity)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_max_left _ _) ha)
    (rpow_nonneg (prod_nonneg fun q _ => by unfold normP; positivity) _)

end QuadraticTwists.Hilbert.Hecke
