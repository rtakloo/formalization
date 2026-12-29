import HilbertMollifierCoefficientSign

/-! §28, TeX lines 6506–6512. The displayed coefficient bound in its
exact form. Since the summands of `x_a` have one sign, the sum without
cutoff is an Euler product:
`∑_{b} τ(b)/N b · N(ab)/φ(ab) = N a/φ(a) · ∏_{p ∤ a} (1 + 2/(p-1))`,
the product over the primes of norm at most `X` outside `S` not
dividing `a`. Any profile with values in `[0,1]` (the sharp cutoff, the
smooth cutoff and their difference) gives
`|x_a| ≤ N a/φ(a) ∏_{p ∤ a}(1+2/(p-1)) ≤ N a/φ(a) ∏_p (1+2/(p-1))`,
with equality in the first inequality when there is no cutoff. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real QuadraticTwists.Squarefree
open scoped Classical
variable {P : Type} [Fintype P]
variable {F : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))} {X : ℝ}
local notation "I" => Ideal (𝓞 F)
local notation "N" => Ideal.absNorm
set_option maxHeartbeats 900000

theorem absTerm_full_sum {p : P → ℝ} (hp : ∀ q, 1 < p q) (a : Divisor P) :
    ∑ d ∈ univ.filter (submask a), absTerm p (fun _ => 1) a d =
      index p a / phi p a * ∏ q, if a q then 1 else 1 + 2/(p q - 1) := by
  let h : P → Bool → ℝ := fun q b =>
    if a q then (if b then p q/(p q - 1) else 0)
    else (if b then 2/p q * (p q/(p q - 1)) else 1)
  have hr : index p a / phi p a * (∏ q, if a q then 1 else 1 + 2/(p q - 1)) =
      ∏ q, ∑ b, h q b := by
    unfold index phi
    rw [← prod_div_distrib,← prod_mul_distrib]
    refine prod_congr rfl fun q _ => ?_
    have h0 : p q ≠ 0 := by linarith [hp q]
    have h1 : p q - 1 ≠ 0 := by linarith [hp q]
    rw [Fintype.sum_bool]
    by_cases ha : a q = true
    · rw [show h q true = p q/(p q - 1) by simp [h,ha],show h q false = 0 by simp [h,ha],
        if_pos ha,if_pos ha,if_pos ha]
      ring
    · rw [show h q true = 2/p q * (p q/(p q - 1)) by simp [h,ha],
        show h q false = 1 by simp [h,ha],if_neg ha,if_neg ha,if_neg ha]
      field_simp
      ring
  rw [hr,Fintype.prod_sum,sum_filter]
  refine sum_congr rfl fun d _ => ?_
  by_cases hs : submask a d
  · rw [if_pos hs]
    unfold absTerm divisors index phi
    rw [mul_one,← prod_div_distrib,← prod_div_distrib,← prod_mul_distrib]
    refine prod_congr rfl fun q _ => ?_
    by_cases ha : a q = true
    · have hd := hs q ha
      simp [Hecke.rest,ha,hd,h]
    · by_cases hd : d q = true <;> simp [Hecke.rest,ha,hd,h]
  · rw [if_neg hs]
    unfold submask at hs
    push_neg at hs
    obtain ⟨q,hq,hd⟩ := hs
    exact (prod_eq_zero (mem_univ q) (by simp [h,hq,hd])).symm

theorem xValue_uncut_abs {p : P → ℝ} (hp : ∀ q, 1 < p q) (a : Divisor P) :
    |xValue p (fun _ => 1) a| =
      index p a / phi p a * ∏ q, if a q then 1 else 1 + 2/(p q - 1) := by
  rw [xValue_abs hp (fun _ => zero_le_one),absTerm_full_sum hp]

theorem xValue_abs_le {p : P → ℝ} (hp : ∀ q, 1 < p q) {w : Divisor P → ℝ}
    (hw : ∀ d, 0 ≤ w d) (hw' : ∀ d, w d ≤ 1) (a : Divisor P) :
    |xValue p w a| ≤
      index p a / phi p a * ∏ q, if a q then 1 else 1 + 2/(p q - 1) := by
  rw [← xValue_uncut_abs hp]
  exact xValue_dominated hp hw hw' a

theorem coprime_cap_le {p : P → ℝ} (hp : ∀ q, 1 < p q) (a : Divisor P) :
    (∏ q, if a q then 1 else 1 + 2/(p q - 1)) ≤ cap p := by
  unfold cap
  refine prod_le_prod (fun q _ => ?_) (fun q _ => ?_)
  · have h : 0 < p q - 1 := by linarith [hp q]
    split
    · exact zero_le_one
    · positivity
  · have h : 0 < p q - 1 := by linarith [hp q]
    split
    · linarith [div_pos (zero_lt_two (α:=ℝ)) h]
    · exact le_rfl

theorem sharp_ideal_exact_bound (S : Set I) (X : ℝ) (u : Divisor (Places S X)) :
    |sharpIdealX S X (sf u)| ≤
      (N (sf u):ℝ) / Nat.card (𝓞 F ⧸ sf u)ˣ *
        ∏ q : Places S X, if q.val ∣ sf u then 1 else 1 + 2/(normP q - 1) := by
  have hp (q : Places S X) : 1 < normP q := one_lt_two.trans_le (normP_lower q)
  have h := xValue_abs_le hp (w := cut (normP (S:=S) (X:=X)) X)
    (fun d => by unfold cut; split <;> norm_num)
    (fun d => by unfold cut; split <;> norm_num) u
  rw [sharpIdealX,bits_sf,sf_norm,sf_totient]
  refine h.trans_eq ?_
  congr 1
  refine prod_congr rfl fun q _ => ?_
  by_cases hq : u q = true
  · rw [if_pos hq,if_pos ((sf_dvd q u).mpr hq)]
  · rw [if_neg hq,if_neg (fun hd => hq ((sf_dvd q u).mp hd))]

theorem sharp_ideal_display_bound (S : Set I) (X : ℝ) (u : Divisor (Places S X)) :
    |sharpIdealX S X (sf u)| ≤
      (N (sf u):ℝ) / Nat.card (𝓞 F ⧸ sf u)ˣ * cap (normP (S:=S) (X:=X)) := by
  have hp (q : Places S X) : 1 < normP q := one_lt_two.trans_le (normP_lower q)
  have h := xValue_abs_le hp (w := cut (normP (S:=S) (X:=X)) X)
    (fun d => by unfold cut; split <;> norm_num)
    (fun d => by unfold cut; split <;> norm_num) u
  have hi : 0 < index normP u := prod_pos fun j _ => by split <;> linarith [hp j]
  have hf : 0 < phi normP u := prod_pos fun j _ => by split <;> linarith [hp j]
  rw [sharpIdealX,bits_sf,sf_norm,sf_totient]
  exact h.trans (mul_le_mul_of_nonneg_left (coprime_cap_le hp u) (div_pos hi hf).le)

end QuadraticTwists.Hilbert.Hecke
