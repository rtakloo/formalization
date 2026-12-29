import HilbertTTRatioCutoffs
import HilbertTTJointRanks
import HilbertTTRankFourier
import HilbertTTActiveVariation

/-! §27, v1 lines 6241–6251. Use one cyclic group for all thresholds
in the ratio expansion. Only the prescribed pairs need be represented,
while the two factors have norm one on their entire domains. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset Real
open scoped Classical
set_option maxHeartbeats 1300000
variable {α β : Type}

def ttRankLoss (n : ℕ) : ℝ := 2*(1+log ((2*(2*n+1):ℕ):ℝ))

def ttSeparated (p : Finset (α × β)) (g : α × β → ℂ) (B : ℝ) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (c : ι → ℂ) (l : ι → α → ℂ) (r : ι → β → ℂ),
    (∑ i ∈ s, ‖c i‖) ≤ B ∧ (∀ i x, ‖l i x‖ = 1) ∧ (∀ i y, ‖r i y‖ = 1) ∧
    ∀ x ∈ p, g x = ∑ i ∈ s, c i * (l i x.1 * r i x.2)

theorem tt_ratio_separation (p : Finset (α × β)) (z : α → ℝ) (w : β → ℝ)
    (hw : ∀ x ∈ p, w x.2 ≠ 0) (f : ℝ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hv : ∀ (r : ℕ → ℝ) (n : ℕ), Monotone r →
      (∀ j ≤ n, ∃ x ∈ p, |z x.1| / |w x.2| = r j) →
      ‖f (r 0)‖ + (∑ j ∈ range n, ‖f (r (j+1)) - f (r j)‖) ≤ B) :
    ttSeparated p (fun x => f (|z x.1| / |w x.2|)) (B * ttRankLoss p.card) := by
  obtain ⟨b,a,_,ha,hf⟩ := tt_ratio_weak_cutoffs p (fun x => z x.1) (fun x => w x.2) hw f B hB hv
  let L := 2*p.card+1
  haveI : NeZero (2*L) := ⟨by unfold L; omega⟩
  let U := p.image Prod.fst
  let W := p.image Prod.snd
  let R := fun i => ttJointList U W z w (b i)
  have hL (i) : (R i).card ≤ L := by
    have hu : U.card ≤ p.card := card_image_le
    have hw' : W.card ≤ p.card := card_image_le
    exact (tt_joint_list_card U W z w (b i)).trans (by unfold L; omega)
  let s := range (p.image (fun x => |z x.1| / |w x.2|)).card
  refine ⟨ℕ × ZMod (2*L),s ×ˢ univ,
    fun i => a i.1 * ttRankCoeff L i.2,
    fun i x => ttRankLeft (R i.1) i.2 (z x),
    fun i y => ttRankRight (R i.1) (b i.1) i.2 (w y),?_,?_,?_,?_⟩
  · rw [sum_product]
    simp only [norm_mul,← mul_sum,← sum_mul]
    exact mul_le_mul ha (tt_rank_l1 L) (sum_nonneg fun _ _ => norm_nonneg _) hB
  · exact fun i x => (tt_rank_unit (R i.1) 0 i.2 (z x) 0).1
  · exact fun i y => (tt_rank_unit (R i.1) (b i.1) i.2 0 (w y)).2
  intro x hx
  dsimp only
  rw [hf x hx,sum_product]
  apply sum_congr rfl
  intro i _
  have hu : x.1 ∈ U := mem_image_of_mem _ hx
  have hw' : x.2 ∈ W := mem_image_of_mem _ hx
  have he := tt_joint_rank_expansion z w (b i) (hL i) (ttRankCoeff L)
    (tt_rank_fourier L) hu hw'
  have hm := congrArg (fun t : ℂ => a i * t) he
  simpa only [R,mul_ite,mul_one,mul_zero,mul_sum,← mul_assoc] using hm

theorem tt_active_separation (p : Finset (α × β)) (z : α → ℝ) (w : β → ℝ)
    {h : ℕ} (hh : 0 < h) (b : Bool) {U W : ℝ} (hu : 0 < U) (hw : 0 < W)
    (hz : ∀ x ∈ p, U ≤ |z x.1| ∧ |z x.1| < 2*U)
    (hy : ∀ x ∈ p, W ≤ |w x.2| ∧ |w x.2| < 2*W) :
    ttSeparated p (fun x => ttActiveAmp h b (|z x.1| / |w x.2|))
      (4 * ttActiveScale h U W * ttRankLoss p.card) := by
  refine tt_ratio_separation p z w (fun x hx => abs_pos.mp (hw.trans_le (hy x hx).1))
    (ttActiveAmp h b) _ (by unfold ttActiveScale; positivity) ?_
  intro r n hm hr
  apply tt_active_variation hh hu hw b r n hm
  intro j hj
  obtain ⟨x,hx,he⟩ := hr j hj
  rw [← he]
  exact tt_active_ratio hu hw (hz x hx) (hy x hx)

theorem tt_rank_loss_pos (n : ℕ) : 0 < ttRankLoss n := by
  have hp : (1:ℝ) ≤ ↑(2*(2*n+1):ℕ) := by exact_mod_cast (by omega : 1 ≤ 2*(2*n+1))
  exact mul_pos zero_lt_two (add_pos_of_pos_of_nonneg zero_lt_one (log_nonneg hp))

theorem tt_rank_loss_polynomial {n m : ℕ} {K C : ℝ} (hk : 1 ≤ K) (hc : 1 ≤ C)
    (hn : (n:ℝ) ≤ C * K^m) :
    ttRankLoss n ≤ 2*(1+log (6*C)+(m:ℝ)) * (1+log K) := by
  have hK := zero_lt_one.trans_le hk
  have hC := zero_lt_one.trans_le hc
  have hb : 1 ≤ C*K^m := one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hk)
  have hl : log ((2*(2*n+1):ℕ):ℝ) ≤ log (6*C*K^m) := by
    apply log_le_log (by positivity)
    push_cast
    linarith
  rw [log_mul (by positivity) (by positivity),log_pow] at hl
  have hp := log_nonneg (by linarith : 1 ≤ 6*C)
  unfold ttRankLoss
  nlinarith [log_nonneg hk,mul_nonneg hp (log_nonneg hk)]

end QuadraticTwists.Hilbert.Hecke
