import HilbertTTInactiveVariation
import HilbertTTRatioSeparation

/-! §27, lines 6220–6250. Each active axis contributes two
oscillatory branches. The inactive axis has just one term with
zero phase. Both use the same fourth-power normalization. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Real Finset
open scoped Classical
set_option maxHeartbeats 1600000

def ttLocalBranches (active : Bool) : Finset Bool := if active then univ else {false}

def ttLocalAngle (h : ℕ) (active b : Bool) (r : ℝ) : ℝ :=
  if active then (if b then 1 else -1) * (2*(h:ℝ)) * arctan (√r) else 0

def ttLocalAmp (h : ℕ) (active b : Bool) (r : ℝ) : ℂ :=
  if active then ttActiveAmp h b r else ttLinePair h r

def ttLocalScale (h : ℕ) (U W P H : ℝ) := 2*ttInactiveScale h U W P H

theorem tt_local_scale_fourth {h : ℕ} (hh : 2 ≤ h) {U W P H : ℝ}
    (hu : 0 < U) (hw : 0 < W) :
    (ttLocalScale h U W P H)^4 * (2*(h:ℝ))^2 * (min U W/max U W) *
      (max 1 (max U W/P))^8 = 16*((2*H^2)^2*(2*H)^6*(32*π^2)^2) := by
  rw [← tt_inactive_scale_fourth (P:=P) (H:=H) hh hu hw,ttLocalScale]
  ring

theorem tt_active_scale_compare {h : ℕ} (hh : 2 ≤ h) {U W P H : ℝ}
    (hu : 0 < U) (hw : 0 < W) (hp : 0 < P) (hH : 1 ≤ H) (hm : max U W ≤ H*P) :
    4*ttActiveScale h U W ≤ ttLocalScale h U W P H := by
  have h0 : 0 < (h:ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hd : 0 < max 1 (max U W/P) := zero_lt_one.trans_le (le_max_left _ _)
  have hle : max 1 (max U W/P) ≤ H := max_le hH ((div_le_iff₀ hp).mpr hm)
  have hr : 0 < min U W/max U W := by positivity
  have hpow : (4*ttActiveScale h U W)^4 * (2*(h:ℝ))^2 * (min U W/max U W) = (32*π)^4 := by
    unfold ttActiveScale
    rw [← mul_div_assoc (4:ℝ),div_pow,show (√(2*(h:ℝ)*√(min U W/max U W)))^4 =
        (2*(h:ℝ))^2*(min U W/max U W) by
          rw [show 4=2*2 by rfl,pow_mul,sq_sqrt (by positivity),mul_pow,sq_sqrt hr.le],
      mul_assoc (_ / _),div_mul_cancel₀ _ (by positivity)]
    ring
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by unfold ttLocalScale ttInactiveScale; positivity)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2*(h:ℝ))^2)
  apply le_of_mul_le_mul_right _ hr
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (max 1 (max U W/P))^8)
  rw [tt_local_scale_fourth hh hu hw,hpow]
  have h8 := (pow_le_pow_left₀ hd.le hle 8).trans
    (pow_le_pow_right₀ hH (by decide : 8 ≤ 10))
  refine (mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ (32*π)^4)).trans ?_
  linarith [show 0 ≤ H^10*π^4 by positivity]

theorem tt_local_expansion {h : ℕ} (hh : 0 < h) {z w : ℝ}
    (hz : z ≠ 0) (hw : w ≠ 0) (ha : 0 < z+w) (active : Bool)
    (hs : active = true ↔ 0 < z ∧ 0 < w) :
    ttLinePair h (-z/w) =
      ∑ b ∈ ttLocalBranches active,
        Complex.exp (↑(ttLocalAngle h active b (|z|/|w|)) * Complex.I) *
          ttLocalAmp h active b (|z|/|w|) := by
  cases active
  · have hn : z*w < 0 := by
      rcases lt_or_gt_of_ne hz with h1|h1
      · exact mul_neg_of_neg_of_pos h1 (by linarith)
      · exact mul_neg_of_pos_of_neg h1 (lt_of_le_of_ne
          (le_of_not_gt (fun h2 => Bool.false_ne_true (hs.mpr ⟨h1,h2⟩))) hw)
    have he : |z|/|w| = -z/w := by
      rw [← abs_div,← abs_neg,← neg_div,abs_of_pos (tt_ext_parameter hn ha).1]
    simp [ttLocalBranches,ttLocalAngle,ttLocalAmp,he]
  · obtain ⟨hz',hw'⟩ := hs.mp rfl
    rw [neg_div,tt_active_split hh (div_pos hz' hw')]
    simp [ttLocalBranches,ttLocalAngle,ttLocalAmp,ttActivePhase,
      abs_of_pos hz',abs_of_pos hw',Fintype.sum_bool,add_comm]

variable {α β : Type}

theorem tt_inactive_separation (p : Finset (α × β)) (z : α → ℝ) (w : β → ℝ)
    {h : ℕ} (hh : 2 ≤ h) {U W P H : ℝ}
    (hp : 0 < P) (hH : 1 ≤ H) (hu : 0 < U) (hw : 0 < W)
    (ha : ∀ x ∈ p, P/H ≤ z x.1+w x.2 ∧ z x.1+w x.2 ≤ H*P)
    (hz : ∀ x ∈ p, U ≤ |z x.1| ∧ |z x.1| < 2*U)
    (hy : ∀ x ∈ p, W ≤ |w x.2| ∧ |w x.2| < 2*W)
    (b : Bool) (hs : ∀ x ∈ p, if b then z x.1 < 0 ∧ 0 < w x.2 else 0 < z x.1 ∧ w x.2 < 0) :
    ttSeparated p (fun x => ttLinePair h (|z x.1| / |w x.2|))
      (ttLocalScale h U W P H * ttRankLoss p.card) :=
  tt_ratio_separation p z w (fun x hx => abs_pos.mp (hw.trans_le (hy x hx).1))
    (ttLinePair h) _ (by unfold ttLocalScale ttInactiveScale; positivity)
    (tt_inactive_box_variation p z w hh hp hH hu hw ha hz hy b hs)

theorem tt_local_separation (p : Finset (α × β)) (hne : p.Nonempty)
    (z : α → ℝ) (w : β → ℝ) {h : ℕ} (hh : 2 ≤ h) {U W P H : ℝ}
    (hp : 0 < P) (hH : 1 ≤ H) (hu : 0 < U) (hw : 0 < W)
    (ha : ∀ x ∈ p, P/H ≤ z x.1+w x.2 ∧ z x.1+w x.2 ≤ H*P)
    (hz : ∀ x ∈ p, U ≤ |z x.1| ∧ |z x.1| < 2*U)
    (hy : ∀ x ∈ p, W ≤ |w x.2| ∧ |w x.2| < 2*W)
    (sz sw : Bool) (hs : ∀ x ∈ p, decide (0 < z x.1) = sz ∧ decide (0 < w x.2) = sw) :
    let a := sz && sw
    let r := fun x : α × β => |z x.1| / |w x.2|
    (∀ x ∈ p, ttLinePair h (-z x.1/w x.2) =
      ∑ b ∈ ttLocalBranches a,
        Complex.exp (↑(ttLocalAngle h a b (r x)) * Complex.I) * ttLocalAmp h a b (r x)) ∧
    ∀ b : Bool, ttSeparated p (fun x => ttLocalAmp h a b (r x))
      (ttLocalScale h U W P H * ttRankLoss p.card) := by
  intro a r
  have h0 (x) (hx : x ∈ p) : 0 < z x.1+w x.2 :=
    (div_pos hp (zero_lt_one.trans_le hH)).trans_le (ha x hx).1
  have hz0 (x) (hx : x ∈ p) : z x.1 ≠ 0 := abs_pos.mp (hu.trans_le (hz x hx).1)
  have hw0 (x) (hx : x ∈ p) : w x.2 ≠ 0 := abs_pos.mp (hw.trans_le (hy x hx).1)
  have hact (x) (hx : x ∈ p) : a = true ↔ 0 < z x.1 ∧ 0 < w x.2 := by
    simp only [a,← (hs x hx).1,← (hs x hx).2,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨fun x hx => tt_local_expansion (by omega) (hz0 x hx) (hw0 x hx)
    (h0 x hx) a (hact x hx),?_⟩
  intro b
  by_cases hac : a = true
  · obtain ⟨x,hx⟩ := hne
    obtain ⟨hz',hw'⟩ := (hact x hx).mp hac
    have hm : max U W ≤ H*P := by
      have hz1 := (hz x hx).1
      have hw1 := (hy x hx).1
      rw [abs_of_pos hz'] at hz1
      rw [abs_of_pos hw'] at hw1
      exact max_le (by linarith [(ha x hx).2]) (by linarith [(ha x hx).2])
    have hle := tt_active_scale_compare hh hu hw hp hH hm
    simp only [ttLocalAmp,hac,if_true]
    obtain ⟨ι,s,c,l,t,hc,he⟩ := tt_active_separation p z w (by omega : 0 < h) b hu hw hz hy
    exact ⟨ι,s,c,l,t,hc.trans (mul_le_mul_of_nonneg_right hle (tt_rank_loss_pos _).le),he⟩
  · simp only [ttLocalAmp,if_neg hac]
    apply tt_inactive_separation p z w hh hp hH hu hw ha hz hy sw
    intro x hx
    have hi : ¬ (0 < z x.1 ∧ 0 < w x.2) := mt (hact x hx).mpr hac
    rw [← (hs x hx).2]
    by_cases hw' : 0 < w x.2
    · simp only [decide_eq_true hw',if_true]
      exact ⟨lt_of_le_of_ne (le_of_not_gt (fun ht => hi ⟨ht,hw'⟩)) (hz0 x hx),hw'⟩
    · simp only [decide_eq_false hw',Bool.false_eq_true,if_false]
      exact ⟨by linarith [h0 x hx],lt_of_le_of_ne (le_of_not_gt hw') (hw0 x hx)⟩

end QuadraticTwists.Hilbert.Hecke
