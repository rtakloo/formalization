import HilbertMollifierEulerIdentify

/-! §28 lines 6475–6483 and 6595–6622. Expand the sum of log norms by
prime powers, keeping distinct ideals of the same norm separate. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {X : ℝ}
local notation "I" => Ideal (𝓞 F)
local notation "N" => Ideal.absNorm
set_option maxHeartbeats 750000

theorem mangoldt_power_dvd {S : Set I} (v : Places S X → ℕ) (q : Places S X) (n : ℕ) :
    q.val^n ∣ idealIndex v ↔ n ≤ v q := by
  let u := fun j : Places S X => if j = q then n else 0
  have eq : idealIndex u = q.val^n := by
    unfold idealIndex
    rw [prod_eq_single q]
    · simp [u]
    · intro j _ h
      simp [u,h]
    simp
  rw [← eq,idealIndex_dvd]
  constructor
  · intro h
    simpa [u] using h q
  intro h j
  by_cases e : j = q
  · simpa [u,e] using h
  simp [u,e]

theorem mangoldt_log_expansion {S : Set I} {a : I} (ha : a ∈ awayIdeals S X) :
    log (N a:ℝ) =
    ∑ q : Places S X, ∑ n ∈ range (Nat.log (N q.val) ⌊X⌋₊ + 1),
      if q.val^(n+1) ∣ a then log (normP q) else 0 := by
  let v := heckeExponents (S:=S) (K:=X) a
  have he : idealIndex v = a := by
    obtain ⟨hn,hu,hc⟩ := (awayIdeals_mem _).mp ha
    refine full_index ?_ hu (fun w => hc _)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hn)
  rw [← he,norm_index,size,log_prod _ _ (fun q _ =>
    pow_ne_zero _ (by linarith [normP_lower q] : normP q ≠ 0))]
  refine sum_congr rfl fun q _ => ?_
  have hq : 1 < N q.val := by
    have h : 2 ≤ N q.val := by exact_mod_cast (show (2:ℝ) ≤ N q.val from normP_lower q)
    omega
  have hd := (mangoldt_power_dvd v q (v q)).mpr le_rfl
  rw [he] at hd
  obtain ⟨hn,hx,_⟩ := (awayIdeals_mem _).mp ha
  have hu : v q ≤ Nat.log (N q.val) ⌊X⌋₊ := by
    apply Nat.le_log_of_pow_le hq
    rw [← map_pow]
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hn))
      (map_dvd N hd)).trans (Nat.le_floor hx)
  simp_rw [mangoldt_power_dvd,← sum_filter]
  have hf : (range (Nat.log (N q.val) ⌊X⌋₊ + 1)).filter (fun n => n+1 ≤ v q) = range (v q) := by
    ext n
    simp only [mem_filter,mem_range]
    omega
  rw [hf,sum_const,card_range,nsmul_eq_mul,log_pow]

theorem mangoldt_multiple_count {p : I} (hp : p ≠ 0) (X : ℝ) :
    ((awayIdeals ∅ X).filter (fun a => p ∣ a)).card =
      (awayIdeals (F:=F) ∅ (X / (N p:ℝ))).card := by
  have hn : 0 < (N p:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hp)
  symm
  refine card_bij (fun a _ => p*a) ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha,hy,_⟩ := (awayIdeals_mem _).mp ha
    refine mem_filter.mpr ⟨(awayIdeals_mem _).mpr ⟨mul_ne_zero hp ha,?_,by simp⟩,dvd_mul_right _ _⟩
    rw [map_mul,Nat.cast_mul,mul_comm]
    exact (le_div_iff₀ hn).mp hy
  · intro a _ b _ h
    exact mul_left_cancel₀ hp h
  · intro a ha
    obtain ⟨ha,b,rfl⟩ := mem_filter.mp ha
    obtain ⟨ha,hy,_⟩ := (awayIdeals_mem _).mp ha
    refine ⟨b,(awayIdeals_mem _).mpr ⟨?_,?_,by simp⟩,rfl⟩
    · intro hb
      exact ha (by rw [hb,Ideal.mul_bot])
    rw [map_mul,Nat.cast_mul,mul_comm] at hy
    exact (le_div_iff₀ hn).mpr hy

theorem ideal_mangoldt_sum (F : Type) [Field F] [NumberField F] (X : ℝ) :
    (∑ a ∈ awayIdeals (F:=F) ∅ X, log (N a:ℝ)) =
    ∑ q : Places (F:=F) ∅ X, ∑ n ∈ range (Nat.log (N q.val) ⌊X⌋₊ + 1),
      ((awayIdeals (F:=F) ∅ (X / normP q^(n+1))).card:ℝ) * log (normP q) := by
  rw [sum_congr rfl (fun _ ha => mangoldt_log_expansion ha),sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mangoldt_multiple_count (pow_ne_zero _ q.property.1),
    map_pow,Nat.cast_pow]
  rfl

theorem mangoldt_geometric_tail {p X : ℝ} (hp : 2 ≤ p) (hx : 0 ≤ X) (m : ℕ) :
    ∑ n ∈ range m, X / p^(n+2) ≤ 2*X / p^2 := by
  have h : 0 < p := by linarith
  induction m with
  | zero => simp only [range_zero,sum_empty]; positivity
  | succ m ih =>
    rw [sum_range_succ']
    have he (n : ℕ) : X / p^(n+1+2) = X / p^(n+2) / p := by
      rw [show n+1+2 = n+2+1 by omega,pow_succ]; ring
    simp_rw [he]
    rw [← sum_div]
    refine (add_le_add (div_le_div_of_nonneg_right ih h.le) le_rfl).trans ?_
    have ht := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hp
    have hu := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*X / p^2 by positivity)
    norm_num
    ring_nf at hu ⊢
    linarith

theorem mangoldt_count_linear {κ C δ : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ δ)
    (count : ∀ Y : ℝ, 1 ≤ Y → |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ*Y| ≤ C*Y^(1-δ))
    {Y : ℝ} (hy : 0 ≤ Y) :
    ((awayIdeals (F:=F) ∅ Y).card : ℝ) ≤ (|κ|+C)*Y := by
  by_cases hh : 1 ≤ Y
  · have hm := rpow_le_self_of_one_le hh (show 1-δ ≤ 1 by linarith)
    rw [add_mul]
    linarith only [(abs_le.mp (count Y hh)).2,mul_le_mul_of_nonneg_left hm hc,
      mul_le_mul_of_nonneg_right (le_abs_self κ) hy]
  have h : awayIdeals (F:=F) ∅ Y = ∅ := by
    refine eq_empty_iff_forall_not_mem.mpr fun a ha => ?_
    obtain ⟨hn,hu,_⟩ := (awayIdeals_mem _).mp ha
    apply hh
    refine le_trans ?_ hu
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hn)
  rw [h,card_empty,Nat.cast_zero]
  positivity

theorem mangoldt_prefix_error {κ C δ : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ δ) (hx : 1 ≤ X)
    (count : ∀ Y : ℝ, 1 ≤ Y → |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ*Y| ≤ C*Y^(1-δ)) :
    |(∑ a ∈ awayIdeals (F:=F) ∅ X, log (N a:ℝ)) - κ*X*idealPrimePrefix (F:=F) ∅ X| ≤
      C * (∑ q : Places (F:=F) ∅ X, log (normP q) * (X/normP q)^(1-δ)) +
      2*(|κ|+C)*X * ∑ q : Places (F:=F) ∅ X, log (normP q) / (normP q)^2 := by
  rw [ideal_mangoldt_sum,idealPrimePrefix,mul_sum,← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
  let p := normP q
  let m := Nat.log (N q.val) ⌊X⌋₊
  have hp : 2 ≤ p := normP_lower q
  have h : 0 < p := by linarith
  have hl : 0 ≤ log p := log_nonneg (by linarith)
  have hy : 1 ≤ X/p := (one_le_div h).mpr q.property.2.2.2
  have hx' := zero_le_one.trans hx
  let A := fun Y => ((awayIdeals (F:=F) ∅ Y).card : ℝ)
  let t := ∑ n ∈ range m, A (X/p^(n+2))*log p
  have ht : 0 ≤ t := sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) hl
  have hu : t ≤ 2*(|κ|+C)*X * (log p / p^2) := by
    calc
      _ ≤ ∑ n ∈ range m, (|κ|+C)*(X/p^(n+2))*log p := by
        exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_right
          (mangoldt_count_linear hc hd count (by positivity)) hl
      _ ≤ (|κ|+C)*(2*X/p^2)*log p := by
        rw [← sum_mul,← mul_sum]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mangoldt_geometric_tail hp hx' m) (by positivity)) hl
      _ = _ := by ring
  rw [sum_range_succ',zero_add,pow_one]
  change |t + A (X/p)*log p - κ*X*(log p/p)| ≤ _
  rw [show t + A (X/p)*log p - κ*X*(log p/p) = (A (X/p)-κ*(X/p))*log p+t by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ (by rwa [abs_of_nonneg ht]))
  rw [abs_mul,abs_of_nonneg hl]
  exact (mul_le_mul_of_nonneg_right (count _ hy) hl).trans_eq (by unfold p; ring)

end QuadraticTwists.Hilbert.Hecke
