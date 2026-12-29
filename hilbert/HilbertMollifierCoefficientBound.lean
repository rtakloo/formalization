import HilbertMollifierSecondMertens

/-! §28 lines 6497–6512. The replacement z is an arbitrary function
on ideals, with its bound imposed only on the actual sharp support. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real QuadraticTwists.Squarefree
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))} {X : ℝ}

def replacedIdealX (S : Set (Ideal (𝓞 F))) (X : ℝ) (z : Ideal (𝓞 F) → ℝ) (a : Ideal (𝓞 F)) :=
  ∑ I ∈ (eligible S X).filter (fun I => a ∣ I),
    let r := Hecke.rest (bits (S:=S) (X:=X) a) (bits I)
    mob r * (divisors r / index normP r) * z I

theorem replacement_cap {z : Ideal (𝓞 F) → ℝ}
    (hz : ∀ I ∈ eligible S X, |z I| ≤ (Ideal.absNorm I : ℝ) / Nat.card (𝓞 F ⧸ I)ˣ)
    {a : Ideal (𝓞 F)} (ha : a ∈ eligible S X) :
    |replacedIdealX S X z a| ≤ cap (normP (S:=S) (X:=X)) := by
  obtain ⟨u,_,rfl⟩ := (product_iff a).mp ((eligible_iff a).mp ha)
  have hp (q : Places S X) : 1 < normP q := one_lt_two.trans_le (normP_lower q)
  let f := fun j (c : Bool) => |Squarefree.inv (normP j) (u j) c|
  calc
    _ ≤ ∑ d : Divisor (Places S X), ∏ j, f j (d j) := by
      unfold replacedIdealX eligible
      rw [sum_filter,sum_image (fun _ _ _ _ h => sf_injective h),sum_filter]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
      have hn : 0 ≤ ∏ j, f j (d j) := prod_nonneg fun j _ => abs_nonneg _
      rw [sf_dvd_mask,bits_sf,bits_sf]
      by_cases hd : index normP d ≤ X
      · rw [if_pos hd]
        by_cases h : submask u d
        · rw [if_pos h]
          have hi := hz (sf d) ((eligible_iff _).mpr ((product_iff _).mpr ⟨d,hd,rfl⟩))
          rw [sf_norm,sf_totient] at hi
          have hm : |mob d| = 1 := by
            rw [mob,Finset.abs_prod]
            exact prod_eq_one fun j _ => by split <;> norm_num
          have hrow : (∏ j, f j (d j)) =
              |tensor (fun j => Squarefree.inv (normP j)) u d| :=
            (Finset.abs_prod _ _).symm
          rw [hrow,row_product hp u d h,abs_mul,abs_mul _ (mob d * index normP d / phi normP d),
            abs_div (mob d * index normP d),abs_mul (mob d),hm,one_mul]
          exact mul_le_mul_of_nonneg_left (hi.trans (by
            rw [← abs_div]
            exact le_abs_self _)) (abs_nonneg _)
        rw [if_neg h,abs_zero]
        exact hn
      rw [if_neg hd,abs_zero]
      exact hn
    _ ≤ _ := by
      rw [← Fintype.prod_sum f]
      exact prod_le_prod (fun j _ => sum_nonneg fun c _ => abs_nonneg _)
        (fun j _ => row_bound (hp j) _)

def coefficientConstant (S : Set (Ideal (𝓞 F))) (hS : S.Finite) (M ε : ℝ) :=
  exp (4 * ((max M (log 2) + hS.toFinset.card) / log 2 +
    |1 - log (log 2)| - log (ε/4)))

theorem cap_epsilon (hS : S.Finite) {K ε M : ℝ} (he : 0 < ε)
    (hx : 2 ≤ X) (hk : X ≤ K)
    (hm : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - log Y| ≤ M) :
    cap (normP (S:=S) (X:=X)) ≤ coefficientConstant S hS M ε * K^ε := by
  have ht := (abs_le.mp (second_mertens_excluded hS hm hx)).2
  have hl := log_pos (show 1 < X by linarith)
  have hp := log_le_sub_one_of_pos (show 0 < ε / 4 * log X by positivity)
  rw [log_mul (by positivity) hl.ne'] at hp
  calc
    _ ≤ ∏ j : Places S X, exp (4 * (1/normP j)) := by
      unfold cap
      apply prod_le_prod
      · intro j _
        have hd : 0 < normP j - 1 := by linarith [normP_lower j]
        positivity
      intro j _
      have hj := normP_lower j
      have hd : 0 < normP j - 1 := by linarith
      have hu : 2/(normP j - 1) ≤ 4/normP j := by
        rw [div_le_div_iff₀ hd (by linarith)]
        linarith
      exact le_trans (by rw [← mul_div_assoc,mul_one]; linarith) (add_one_le_exp _)
    _ ≤ _ := by
      rw [← Real.exp_sum,← mul_sum,coefficientConstant,rpow_def_of_pos (by linarith : 0 < K),
        ← exp_add]
      exact exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right (log_le_log (by linarith : 0 < X) hk) he.le])

theorem replacedIdealX_epsilon (hS : S.Finite) {K ε M : ℝ} (he : 0 < ε)
    (hx : 2 ≤ X) (hk : X ≤ K)
    (hm : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - log Y| ≤ M)
    {z : Ideal (𝓞 F) → ℝ}
    (hz : ∀ I ∈ eligible S X, |z I| ≤ (Ideal.absNorm I : ℝ) / Nat.card (𝓞 F ⧸ I)ˣ)
    {a : Ideal (𝓞 F)} (ha : a ∈ eligible S X) :
    |replacedIdealX S X z a| ≤ coefficientConstant S hS M ε * K^ε :=
  (replacement_cap hz ha).trans (cap_epsilon hS he hx hk hm)

theorem sharpIdealX_epsilon (hS : S.Finite) {K ε M : ℝ} (he : 0 < ε)
    (hx : 2 ≤ X) (hk : X ≤ K)
    (hm : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - log Y| ≤ M)
    (a : Ideal (𝓞 F)) :
    |sharpIdealX S X a| ≤ coefficientConstant S hS M ε * K^ε := by
  have hp (q : Places S X) : 1 < normP q := one_lt_two.trans_le (normP_lower q)
  rw [sharpIdealX,← coeff_mobius hp]
  refine le_trans (coeff_bound hp ?_ _) (cap_epsilon hS he hx hk hm)
  intro d
  unfold cut
  split <;> norm_num

end QuadraticTwists.Hilbert.Hecke
