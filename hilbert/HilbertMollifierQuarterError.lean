import HilbertMollifierTraceError
import HilbertMollifierFirstError

/-! §28 lines 6515–6558. Sum half-open blocks retaining the original
cutoff, then use the two halves of the epsilon allowance. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real Filter QuadraticTwists.Squarefree
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))} {X K θ : ℝ}
local notation "I" => Ideal (𝓞 F)
local notation "N" => Ideal.absNorm
set_option maxHeartbeats 650000

def quarterBlocks (S : Set I) (K D e : ℝ) (E : I → ℝ) :=
  ∀ R : ℝ, 1 ≤ R → R ≤ K^(2/3:ℝ) → ∀ n : ℕ, (2:ℝ)^n ≤ R →
    ∑ m ∈ (awayIdeals S R).filter (fun m => (2:ℝ)^n ≤ (N m:ℝ) ∧ (N m:ℝ) < 2*2^n),
      |E m| / √(N m:ℝ) ≤ D*K^(-1/3+e)*√((2:ℝ)^n)

theorem quarter_prefix {D e R : ℝ} {E : I → ℝ} (hd : 0 ≤ D) (hk : 1 ≤ K)
    (h : quarterBlocks S K D e E) (hr : 1 ≤ R) (hu : R ≤ K^(2/3:ℝ)) :
    ∑ m ∈ awayIdeals S R, |E m| / √(N m:ℝ) ≤ 4*(D*K^(-1/3+e))*√R := by
  let B := D*K^(-1/3+e)
  have hk' : 0 < K := by linarith
  have hb : 0 ≤ B := by unfold B; positivity
  let t := awayIdeals S R
  let f := fun m : I => |E m| / √(N m:ℝ)
  let s := fun n : ℕ => t.filter (fun m => (N m:ℝ) < 2*2^n)
  have aux (n : ℕ) (hn : (2:ℝ)^n ≤ R) :
      ∑ m ∈ s n, f m ≤ 4*B*√((2:ℝ)^n) := by
    induction n with
    | zero =>
      have he : s 0 = t.filter (fun m => (2:ℝ)^0 ≤ (N m:ℝ) ∧ (N m:ℝ) < 2*2^0) := by
        refine filter_congr fun m hm => ?_
        have ht := ((awayIdeals_mem _).mp hm).1
        have hv : 1 ≤ (N m:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp ht)
        simp [hv]
      rw [he]
      exact (h R hr hu 0 hn).trans (mul_le_mul_of_nonneg_right (show B ≤ 4*B by linarith) (by positivity))
    | succ n ih =>
      have he : s n ⊆ s (n+1) := by
        intro m hm
        obtain ⟨ha,hb'⟩ := mem_filter.mp hm
        apply mem_filter.mpr
        rw [pow_succ]
        exact ⟨ha,by linarith [show 0 < (2:ℝ)^n by positivity]⟩
      have eq : s (n+1) \ s n = t.filter
          (fun m => (2:ℝ)^(n+1) ≤ (N m:ℝ) ∧ (N m:ℝ) < 2*2^(n+1)) := by
        ext m
        simp only [s,mem_sdiff,mem_filter,pow_succ',not_and,not_lt]
        tauto
      rw [← sum_sdiff he,eq]
      have hn' : (2:ℝ)^n ≤ R := by rw [pow_succ] at hn; linarith [show 0 < (2:ℝ)^n by positivity]
      refine (add_le_add (h R hr hu _ hn) (ih hn')).trans ?_
      change B * _ + _ ≤ _
      rw [pow_succ,sqrt_mul (by positivity)]
      have hs : (4:ℝ) ≤ 3*√2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg 2]
      linarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ B*√((2:ℝ)^n) by positivity)]
  let n := Nat.log 2 ⌊R⌋₊
  have hn : (2:ℝ)^n ≤ R := by
    have ha : 2^n ≤ ⌊R⌋₊ := Nat.pow_log_le_self 2 (Nat.ne_of_gt (Nat.floor_pos.mpr hr))
    exact_mod_cast (Nat.le_floor_iff (by linarith : 0 ≤ R)).mp ha
  have he : t = s n := by
    symm
    refine filter_true_of_mem fun m hm => ?_
    have ht : N m ≤ ⌊R⌋₊ := Nat.le_floor ((awayIdeals_mem _).mp hm).2.1
    rw [← pow_succ']
    exact_mod_cast ht.trans_lt (Nat.lt_pow_succ_log_self one_lt_two ⌊R⌋₊)
  change ∑ m ∈ t, f m ≤ 4*B*√R
  rw [he]
  exact (aux n hn).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hn) (by positivity))

theorem square_away (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime) :
    (squareTriples S X).image (fun z => traceIndex (reducedPair z)) ⊆ awayIdeals S (X^2) := by
  intro m hm
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hm
  have ht (a : I) (ha : a ∈ eligible S X) := (awayIdeals_mem _).mp (eligible_away hs ha)
  obtain ⟨hr,heq⟩ := hecke_range _ _ (fun a ha => ⟨(ht a ha).1,(ht a ha).2.1⟩) z hz
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_product.mp (mem_filter.mp hz).1).1
  refine (awayIdeals_mem _).mpr ⟨?_,hr,?_⟩
  · intro h
    change traceIndex (reducedPair z) = 0 at h
    rw [h,mul_zero] at heq
    exact mul_ne_zero (ht _ ha).1 (ht _ hb).1 heq.symm
  intro p hp h
  have hd := dvd_mul_of_dvd_right h (z.2^2)
  rw [heq] at hd
  exact ((Ideal.prime_of_isPrime (hs p hp).1 (hs p hp).2).dvd_or_dvd hd).elim
    ((ht _ ha).2.2 p hp) ((ht _ hb).2.2 p hp)

def squareTraceError (S : Set I) (X : ℝ) (x E : I → ℝ) :=
  ∑ a ∈ eligible S X, ∑ b ∈ eligible S X,
    ∑ d ∈ (eligible S X).filter (fun d => d ∣ a ∧ d ∣ b),
      x a * x b / (√(N a:ℝ)*√(N b:ℝ)) * E (factorOut d a * factorOut d b)

theorem square_quarter_bound (hS : S.Finite) (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime)
    {κ C δ M D ε : ℝ} (he : 0 < ε) (hk : 1 ≤ K) (hx : 2 ≤ X) (hu : X^2 ≤ K^(2/3:ℝ))
    (hd : 0 < δ) (hc : 0 ≤ C) (hD : 0 ≤ D)
    (count : ∀ Y : ℝ, 1 ≤ Y → |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ C * Y ^ (1 - δ))
    (hp : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - log Y| ≤ M)
    {x E : I → ℝ} (hw : ∀ a ∈ eligible S X, |x a| ≤ cap (normP (S:=S) (X:=X)))
    (h : quarterBlocks S K D (ε/2) E) :
    |squareTraceError S X x E| ≤
      4*squareErrorCost S hS κ C δ M (ε/2)*D*K^(-1/3+ε)*X := by
  have ht : X ≤ K := by
    have hl := rpow_le_rpow_of_exponent_le hk (show (2:ℝ)/3 ≤ 1 by norm_num)
    rw [rpow_one] at hl
    nlinarith
  have hk' : 0 < K := by linarith
  have hb := square_trace_absolute hS (half_pos he) hx ht hd hc count hp hw E
  have hn : 0 ≤ squareErrorCost S hS κ C δ M (ε/2) * K^(ε/2) := by
    unfold squareErrorCost divisorCost lossBase reciprocalCost coefficientConstant
    positivity
  refine le_trans ?_ (hb.trans ((mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg (square_away (X:=X) hs)
      (fun _ _ _ => by positivity)).trans (quarter_prefix hD hk h (by nlinarith) hu)) hn).trans_eq ?_))
  · unfold squareTraceError
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
    rw [abs_mul]
  · rw [sqrt_sq (by linarith : 0 ≤ X),show (-1:ℝ)/3+ε = ε/2+(-1/3+ε/2) by ring,rpow_add hk' (ε/2) (-1/3+ε/2)]
    ring

theorem sharp_square_cap (a : I) :
    |sharpIdealX S X a| ≤ cap (normP (S:=S) (X:=X)) := by
  have hp (q : Places S X) : 1 < normP q := one_lt_two.trans_le (normP_lower q)
  rw [sharpIdealX,← coeff_mobius hp]
  refine coeff_bound hp ?_ _
  intro d
  unfold cut
  split <;> norm_num

theorem square_quarter_decay (hS : S.Finite) (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime)
    {κ C δ M D ε : ℝ} (he : 0 < ε) (ht : 0 < θ) (hl : θ + ε < 1/3)
    (hd : 0 < δ) (hc : 0 ≤ C) (hD : 0 ≤ D)
    (count : ∀ Y : ℝ, 1 ≤ Y → |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ C * Y ^ (1 - δ))
    (hp : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - log Y| ≤ M)
    (x E : ℝ → I → ℝ)
    (hw : ∀ᶠ K : ℝ in atTop, x K = sharpIdealX S (K^θ) ∨
      ∃ z, x K = replacedIdealX S (K^θ) z ∧
        ∀ a ∈ eligible S (K^θ), |z a| ≤ (N a:ℝ) / Nat.card (𝓞 F ⧸ a)ˣ)
    (h : ∀ᶠ K : ℝ in atTop, quarterBlocks S K D (ε/2) (E K)) :
    Tendsto (fun K : ℝ => squareTraceError S (K^θ) (x K) (E K)) atTop (nhds 0) := by
  let A := 4*squareErrorCost S hS κ C δ M (ε/2)*D
  have hm := (tendsto_rpow_neg_atTop (show 0 < 1/3-ε-θ by linarith)).const_mul A
  rw [mul_zero] at hm
  apply squeeze_zero_norm' _ hm
  filter_upwards [hw,h,eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop ht).eventually
    (eventually_ge_atTop 2)] with K hw' h' hk hx
  have hk' : 0 < K := by linarith
  have hu : (K^θ)^2 ≤ K^(2/3:ℝ) := by
    rw [← rpow_mul_natCast hk'.le]
    apply rpow_le_rpow_of_exponent_le hk
    norm_num
    linarith
  rw [Real.norm_eq_abs,show -(1/3-ε-θ) = -1/3+ε+θ by ring,rpow_add hk',← mul_assoc]
  refine square_quarter_bound hS hs he hk hx hu hd hc hD count hp ?_ h'
  intro a ha
  rcases hw' with heq|⟨z,heq,hz⟩
  · rw [heq]; exact sharp_square_cap _
  · rw [heq]; exact replacement_cap hz ha

end QuadraticTwists.Hilbert.Hecke
