import HilbertTTRatioSeparation

/-! §27, v1 lines 6249–6257. Multiply the separated amplitudes
without enlarging the occupied set. Pass the unit factors into the
two coefficients while the phase and remaining weights stay fixed. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset Real
open scoped Classical
set_option maxHeartbeats 1300000
variable {α β V : Type} {p : Finset (α × β)} {f g : α × β → ℂ} {A B : ℝ}

theorem tt_separated_nonneg (hf : ttSeparated p f A) : 0 ≤ A := by
  obtain ⟨_,_,_,_,_,hc,_⟩ := hf
  exact (sum_nonneg fun _ _ => norm_nonneg _).trans hc

theorem tt_separated_mono (hf : ttSeparated p f A) (hab : A ≤ B) : ttSeparated p f B := by
  obtain ⟨ι,s,c,l,r,hc,h⟩ := hf
  exact ⟨ι,s,c,l,r,hc.trans hab,h⟩

theorem tt_separated_mul (hf : ttSeparated p f A) (hg : ttSeparated p g B) :
    ttSeparated p (fun x => f x * g x) (A*B) := by
  have ha := tt_separated_nonneg hf
  obtain ⟨ι,s,c,l,r,hc,hl,hr,he⟩ := hf
  obtain ⟨κ,t,d,u,v,hd,hu,hv,hh⟩ := hg
  refine ⟨ι × κ,s ×ˢ t,fun i => c i.1 * d i.2,
    fun i x => l i.1 x * u i.2 x,fun i y => r i.1 y * v i.2 y,?_,?_,?_,?_⟩
  · rw [sum_product]
    simp only [norm_mul,← mul_sum,← sum_mul]
    exact mul_le_mul hc hd (sum_nonneg fun _ _ => norm_nonneg _) ha
  · intro i x
    rw [norm_mul,hl,hu,one_mul]
  · intro i y
    rw [norm_mul,hr,hv,one_mul]
  intro x hx
  dsimp only
  rw [he x hx,hh x hx,sum_product,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem tt_separated_prod (s : Finset V) (a : V → α × β → ℂ) (D : V → ℝ)
    (hs : ∀ v ∈ s, ttSeparated p (a v) (D v)) :
    ttSeparated p (fun x => ∏ v ∈ s, a v x) (∏ v ∈ s, D v) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact ⟨Unit,univ,fun _ => 1,fun _ _ => 1,fun _ _ => 1,by simp⟩
  | @insert v s hv ih =>
    simp only [prod_insert hv]
    exact tt_separated_mul (hs v (mem_insert_self _ _))
      (ih (fun i hi => hs i (mem_insert_of_mem hi)))

theorem tt_separated_contract (hf : ttSeparated p f A) (w : α × β → ℂ)
    {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ (l : α → ℂ) (r : β → ℂ), (∀ x, ‖l x‖ ≤ 1) → (∀ y, ‖r y‖ ≤ 1) →
      ‖∑ x ∈ p, l x.1 * r x.2 * w x‖ ≤ M) :
    ‖∑ x ∈ p, f x * w x‖ ≤ A * M := by
  obtain ⟨ι,s,c,l,r,hc,hl,hr,he⟩ := hf
  have eq : ∑ x ∈ p, f x * w x =
      ∑ i ∈ s, c i * ∑ x ∈ p, l i x.1 * r i x.2 * w x := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    rw [he x hx,sum_mul]
    exact sum_congr rfl fun i _ => by ring
  rw [eq]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hc hm))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h (l i) (r i) (fun x => (hl i x).le)
    (fun y => (hr i y).le)) (norm_nonneg _)

theorem tt_separated_log_product [Fintype V] (a : V → α × β → ℂ) (D : V → ℝ)
    (hs : ∀ v, ttSeparated p (a v) (D v * ttRankLoss p.card))
    {K C : ℝ} {m : ℕ} (hk : 1 ≤ K) (hc : 1 ≤ C) (hn : (p.card:ℝ) ≤ C*K^m) :
    ttSeparated p (fun x => ∏ v, a v x)
      ((∏ v, D v) * (2*(1+log (6*C)+(m:ℝ)) * (1+log K))^(Fintype.card V)) := by
  have hp := tt_rank_loss_pos p.card
  have hd (v) : 0 ≤ D v := nonneg_of_mul_nonneg_left (tt_separated_nonneg (hs v)) hp
  have h := tt_separated_prod univ a (fun v => D v * ttRankLoss p.card) (fun v _ => hs v)
  rw [prod_mul_distrib,prod_const,card_univ] at h
  exact tt_separated_mono h (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp.le (tt_rank_loss_polynomial hk hc hn) _) (prod_nonneg fun v _ => hd v))

theorem tt_separated_log_loss (d m : ℕ) {C ε : ℝ} (hc : 1 ≤ C) (he : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ K : ℝ, 1 ≤ K →
      (2*(1+log (6*C)+(m:ℝ)) * (1+log K))^d ≤ L*K^ε := by
  let δ := ε / ((d:ℝ)+1)
  let P := 2*(1+log (6*C)+(m:ℝ))
  have hδ : 0 < δ := by unfold δ; positivity
  have hp : 0 < P := by
    have hl := log_nonneg (by linarith : 1 ≤ 6*C)
    unfold P
    positivity
  refine ⟨(P*(1+1/δ))^d,by positivity,?_⟩
  intro K hk
  have hk0 := zero_lt_one.trans_le hk
  have hl := log_nonneg hk
  have ht : 1+log K ≤ (1+1/δ)*K^δ := by
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    exact add_le_add (one_le_rpow hk hδ.le) (log_le_rpow_div hk0.le hδ)
  have hd : δ * d ≤ ε := by
    have h : δ * ((d:ℝ)+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  refine (pow_le_pow_left₀ (mul_nonneg hp.le (by positivity))
    (mul_le_mul_of_nonneg_left ht hp.le) d).trans ?_
  rw [← mul_assoc,mul_pow,← rpow_mul_natCast hk0.le]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hk hd) (by positivity)

theorem tt_separated_weighted_sum [Fintype V] (m : ℕ) {C ε : ℝ}
    (hc : 1 ≤ C) (he : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ (K : ℝ) (p : Finset (α × β))
      (a : V → α × β → ℂ) (D : V → ℝ) (u : α → ℂ) (v : β → ℂ)
      (w : α × β → ℂ) (M : ℝ), 1 ≤ K → (p.card:ℝ) ≤ C*K^m →
      (∀ j, ttSeparated p (a j) (D j * ttRankLoss p.card)) →
      (∀ x, ‖u x‖ ≤ 1) → (∀ y, ‖v y‖ ≤ 1) → 0 ≤ M →
      (∀ (l : α → ℂ) (r : β → ℂ), (∀ x, ‖l x‖ ≤ 1) → (∀ y, ‖r y‖ ≤ 1) →
        ‖∑ x ∈ p, l x.1 * r x.2 * w x‖ ≤ M) →
      ‖∑ x ∈ p, (∏ j, a j x) * (u x.1 * v x.2 * w x)‖ ≤
        (∏ j, D j) * (L * K^ε) * M := by
  obtain ⟨L,hL,hlog⟩ := tt_separated_log_loss (Fintype.card V) m hc he
  refine ⟨L,hL,?_⟩
  intro K s a D u v w M hk hn hs hu hv hm hb
  have hd (j) : 0 ≤ D j := nonneg_of_mul_nonneg_left
    (tt_separated_nonneg (hs j)) (tt_rank_loss_pos _)
  have hf := tt_separated_mono (tt_separated_log_product a D hs hk hc hn)
    (mul_le_mul_of_nonneg_left (hlog K hk) (prod_nonneg fun j _ => hd j))
  refine tt_separated_contract hf (fun x => u x.1 * v x.2 * w x) hm ?_
  intro l r hl hr
  refine le_trans (le_of_eq ?_) (hb (fun x => l x * u x) (fun y => r y * v y) ?_ ?_)
  · exact congrArg norm (sum_congr rfl fun _ _ => by ring)
  · intro x
    rw [norm_mul]
    exact mul_le_one₀ (hl x) (norm_nonneg _) (hu x)
  intro y
  rw [norm_mul]
  exact mul_le_one₀ (hr y) (norm_nonneg _) (hv y)

end QuadraticTwists.Hilbert.Hecke
