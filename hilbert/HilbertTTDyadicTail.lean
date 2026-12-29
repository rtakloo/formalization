import HilbertTTBoxShapes
import HilbertTTBoxCost

/-! §27, lines 6196–6206. Sum absolute box costs with the signed shape
count. The fourth-power loss is (TD)^(1/8), hence (TD)^(1/32)
before taking account of the shapes. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset Real
open scoped Classical
set_option maxHeartbeats 1600000

theorem tt_shape_absorb (d : ℕ) (C : ℝ) (hc : 0 ≤ C) :
    ∃ A : ℝ, 0 < A ∧ ∀ X : ℝ, 1 ≤ X →
      (2*(2*(C+((d:ℝ)+1)*logb 2 (2*X))+1))^(2*d) ≤ A * X^(1/32:ℝ) := by
  let δ : ℝ := 1/32/(((2*d:ℕ):ℝ)+1)
  have hp : 0 < δ := by unfold δ; positivity
  have h2 : 0 < log 2 := log_pos (by norm_num)
  let B := 2*(2*(C+((d:ℝ)+1)*(1/δ/log 2))+1)
  refine ⟨B^(2*d)*2^(1/32:ℝ),by unfold B; positivity,?_⟩
  intro X hx
  have hx0 := zero_lt_one.trans_le hx
  have hx' : 1 ≤ 2*X := by linarith
  have h1 := one_le_rpow hx' hp.le
  have hlog : logb 2 (2*X) ≤ (1/δ/log 2)*(2*X)^δ := by
    rw [logb,show 1/δ/log 2*(2*X)^δ = (2*X)^δ/δ/log 2 by ring]
    exact div_le_div_of_nonneg_right (log_le_rpow_div (by positivity) hp) h2.le
  have hδ : δ*((2*d:ℕ):ℝ) ≤ 1/32 := by
    have he : δ*(((2*d:ℕ):ℝ)+1) = 1/32 := div_mul_cancel₀ _ (by positivity)
    linarith
  have h0 := logb_nonneg (by norm_num : (1:ℝ)<2) hx'
  calc
    _ ≤ (B*(2*X)^δ)^(2*d) := by
      apply pow_le_pow_left₀ (by positivity)
      unfold B
      linarith only [h1,mul_le_mul_of_nonneg_left h1 hc,
        mul_le_mul_of_nonneg_left hlog (show 0 ≤ (d:ℝ)+1 by positivity)]
    _ ≤ B^(2*d)*(2*X)^(1/32:ℝ) := by
      rw [mul_pow,← rpow_mul_natCast (by positivity)]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hx' hδ) (by positivity)
    _ = _ := by rw [Real.mul_rpow (by norm_num) hx0.le,mul_assoc]

theorem tt_block_geometric (A B K T Z : ℝ) (n : ℕ)
    (ha : 0 < A) (hb : 0 < B) (hk : 1 ≤ K) (ht : 1 ≤ T)
    (htk : T ≤ K^(2/3:ℝ)) (hz : 0 ≤ Z)
    (h : Z^4*K^2*((2:ℝ)^n)^2 ≤ B^4*T^6*(T*2^n)^(1/8:ℝ)) :
    let W := A*(T*2^n)^(1/32:ℝ)*Z
    let G := A*B*((2:ℝ)^(-1/16:ℝ))^n
    W ≤ G*K ∧ (K^6 < 2^n → W ≤ G/K) := by
  intro W G
  have hk0 := zero_lt_one.trans_le hk
  have ht0 := zero_lt_one.trans_le ht
  have hd : 0 < (2:ℝ) := by norm_num
  rcases hz.eq_or_lt with rfl|hz'
  · simp only [W,mul_zero]; unfold G; constructor <;> intros <;> positivity
  have hlog := log_le_log (by positivity) h
  have ht' := log_le_log ht0 htk
  rw [log_rpow hk0] at ht'
  have hD := log_nonneg (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=n))
  have hK := log_nonneg hk
  unfold W G
  constructor
  · rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity) only [log_mul,log_pow,log_rpow] at hlog hD ⊢
    push_cast at hlog ⊢
    linarith
  · intro htail
    have hd' := log_le_log (by positivity) htail.le
    rw [← log_le_log_iff (by positivity) (by positivity),log_div (by positivity) hk0.ne']
    simp (disch := positivity) only [log_mul,log_pow,log_rpow] at hlog hd' ⊢
    push_cast at hlog hd' ⊢
    linarith

theorem tt_dyadic_tail {ι κ : Type} (d : ℕ) (C B : ℝ) (hc : 0 ≤ C) (hb : 0 < B) :
    ∃ M : ℝ, 0 < M ∧ ∀ (K T : ℝ) (s : ℕ → Finset ι) (p : ℕ → ι → Finset κ)
      (g : ℕ → ι → κ → ℂ), 1 ≤ K → 1 ≤ T → T ≤ K^(2/3:ℝ) →
      (∀ n, ((s n).card:ℝ) ≤ (2*(2*(C+((d:ℝ)+1)*logb 2 (2*T*2^n))+1))^(2*d)) →
      (∀ n, ∀ i ∈ s n, (∑ j ∈ p n i, ‖g n i j‖)^4*K^2*((2:ℝ)^n)^2 ≤
        B^4*T^6*(T*2^n)^(1/8:ℝ)) →
      let w := fun n => ∑ i ∈ s n, ∑ j ∈ p n i, ‖g n i j‖
      Summable w ∧ (∑' n, w n) ≤ M*K ∧
      (∑' n, if K^6 < 2^n then w n else 0) ≤ M/K := by
  obtain ⟨A,ha,ha'⟩ := tt_shape_absorb d C hc
  let r := (2:ℝ)^(-1/16:ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let G := fun n : ℕ => A*B*r^n
  have hg : Summable G := (summable_geometric_of_lt_one hr.le hr').mul_left _
  have hg0 (n : ℕ) : 0 < G n := by unfold G; positivity
  refine ⟨∑' n, G n,hg.tsum_pos (fun n => (hg0 n).le) 0 (hg0 0),?_⟩
  intro K T s p g hk ht htk hs hp w
  have hk0 := zero_lt_one.trans_le hk
  have hw (n : ℕ) : 0 ≤ w n := sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
  have h (n : ℕ) : w n ≤ G n*K ∧ (K^6 < 2^n → w n ≤ G n/K) := by
    rcases (s n).eq_empty_or_nonempty with h0|hn
    · have := hg0 n
      simp only [w,h0,sum_empty]
      constructor <;> intros <;> positivity
    obtain ⟨i,hi,hmax⟩ := (s n).exists_max_image (fun i => ∑ j ∈ p n i, ‖g n i j‖) hn
    have hcard := hs n
    rw [mul_assoc 2 T] at hcard
    have hcost := (sum_le_card_nsmul _ _ _ hmax)
    rw [nsmul_eq_mul] at hcost
    have hz : 0 ≤ ∑ j ∈ p n i, ‖g n i j‖ := sum_nonneg fun _ _ => norm_nonneg _
    have hbound := hcost.trans (mul_le_mul_of_nonneg_right
      (hcard.trans (ha' _ (one_le_mul_of_one_le_of_one_le ht (one_le_pow₀ (by norm_num))))) hz)
    obtain ⟨h1,h2⟩ := tt_block_geometric A B K T _ n ha hb hk ht htk hz (hp n i hi)
    exact ⟨hbound.trans h1,fun htail => hbound.trans (h2 htail)⟩
  have hw' := Summable.of_nonneg_of_le hw (fun n => (h n).1) (hg.mul_right K)
  refine ⟨hw',?_,?_⟩
  · rw [← tsum_mul_right]
    exact hw'.tsum_le_tsum (fun n => (h n).1) (hg.mul_right K)
  · let f := fun n : ℕ => if K^6 < 2^n then w n else 0
    have h0 (n : ℕ) : 0 ≤ f n := by unfold f; split; exact hw n; exact le_rfl
    have hl (n : ℕ) : f n ≤ G n/K := by
      unfold f
      split
      · exact (h n).2 ‹_›
      · exact div_nonneg (hg0 n).le hk0.le
    rw [← tsum_div_const]
    exact (Summable.of_nonneg_of_le h0 hl (hg.div_const K)).tsum_le_tsum hl (hg.div_const K)

end QuadraticTwists.Hilbert.Hecke
