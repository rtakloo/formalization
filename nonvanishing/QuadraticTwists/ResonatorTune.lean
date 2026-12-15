import QuadraticTwists.ResonatorTable

/-! # Calibrating the resonator with the finite prime sum
Write t = log log k and z = sqrt(log k / t). Use the window
t < log p ≤ M t and choose Y so that the gain 2 ∑ u is exactly b z.
This needs a lower bound only on ∑ 1/(p log p).
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Large
open Real Filter Topology Finset Sieve TraceError Resonance

abbrev width (k : ℝ) := log (log k)
theorem scale_sq {k : ℝ} (hk : 1 < log k) : scale k ^ 2 * width k = log k := by
  have hp := zero_lt_one.trans hk
  have ht := Real.log_pos hk
  rw [scale,Real.sq_sqrt (by positivity),div_mul_cancel₀ _ ht.ne']

variable (P : Pair) (M b k : ℝ)

def tune := |b * scale k / (2 * size P (width k) M)|
def tuned := table P (width k) M (tune P M b k) (abs_nonneg _)

theorem calibrated {β : ℝ} (hk : 1 < log k) (hb : 0 < b) (hβ : 0 < β)
    (h : β ≤ 2 * width k * size P (width k) M) :
    2 * (∑ p, (tuned P M b k).P.u p) = b*scale k ∧
    tune P M b k ≤ b/β * (width k * scale k) ∧
    tune P M b k * (∑ p, (tuned P M b k).P.u p) ≤ b^2/(2*β)*log k := by
  let t := width k
  let z := scale k
  let S := size P t M
  have ht : 0 < t := Real.log_pos hk
  have hz : 0 < z := Real.sqrt_pos.mpr (div_pos (zero_lt_one.trans hk) ht)
  have hs : 0 < S := pos_of_mul_pos_right (hβ.trans_le h) (by unfold width; positivity)
  have he : tune P M b k = b*z/(2*S) := abs_of_pos (by positivity)
  have hu : 2 * (∑ p, (tuned P M b k).P.u p) = b*z := by
    rw [tuned,table_sum,he]
    change 2 * (b*z/(2*S) * S) = b*z
    field_simp; ring
  have hy : tune P M b k ≤ b/β * (t*z) := by
    rw [he,div_le_iff₀ (by positivity)]
    calc
      b*z = b/β*z * β := by field_simp
      _ ≤ b/β*z * (2*t*S) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  refine ⟨hu,hy,?_⟩
  have hu' : (∑ p, (tuned P M b k).P.u p) = b*z/2 := by linarith only [hu]
  rw [hu',← scale_sq hk]
  apply (mul_le_mul_of_nonneg_right hy (show 0 ≤ b*z/2 by positivity)).trans_eq
  change _ = b^2/(2*β)*(z^2*t)
  ring

theorem amp_gain {Y : ℝ} (hY : 0 ≤ Y) (p : ℕ) (hp : 1 < (p:ℝ)) :
    gain Y p ≤ amp Y p := by
  have hl := Real.log_pos hp
  have hq := zero_lt_one.trans hp
  rw [gain,amp,reciprocal,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_left hY (by positivity)
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨hq.le,by nlinarith⟩) hl.le)

theorem tuned_small {β s a : ℝ} (hk : 1 < log k) (hb : 0 < b) (hβ : 0 < β)
    (h : β ≤ 2 * width k * size P (width k) M) (hs : 0 < s)
    (hu : b/β ≤ s * √(width k)) (hl : M ≤ s*a * scale k ^ 2) :
    ∀ p, (tuned P M b k).P.u p ≤ s ∧ |(tuned P M b k).P.g p| ≤ s ∧
      (tuned P M b k).P.ℓ p ≤ s * (a * log k) := by
  intro p
  let t := width k
  let z := scale k
  have ht : 0 < t := Real.log_pos hk
  have hz : 0 < z := Real.sqrt_pos.mpr (div_pos (zero_lt_one.trans hk) ht)
  have hp := window_pos P t M p
  have hp0 := zero_lt_one.trans hp
  have hy : 0 ≤ tune P M b k := abs_nonneg _
  obtain ⟨_,_,he,hp',hm⟩ := in_window P p.property
  change exp (log (log k)) < (p.val:ℝ) at he
  rw [Real.exp_log (zero_lt_one.trans hk)] at he
  have hg : 0 ≤ amp (tune P M b k) p.val := by
    have hlog := Real.log_pos hp
    unfold amp
    positivity
  have hsqrt : √t*z ≤ √(p.val:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt ht.le,mul_comm]
    exact (scale_sq hk).le.trans he.le
  have hu' : amp (tune P M b k) p.val ≤ s := by
    rw [amp,div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr hp0) (Real.log_pos hp))]
    calc
      _ ≤ b/β * (t*z) := (calibrated P M b k hk hb hβ h).2.1
      _ ≤ s*√t * (t*z) := mul_le_mul_of_nonneg_right hu (by positivity)
      _ = s*(√t*z*t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul hsqrt hp'.le ht.le (by positivity)) hs.le
  have ha : log p.val ≤ s * (a * log k) := by
    apply hm.trans
    have he' := mul_le_mul_of_nonneg_right hl ht.le
    rw [mul_assoc,scale_sq hk,mul_assoc] at he'
    exact he'
  exact ⟨(amp_gain hy _ hp).trans hu',(abs_of_nonneg hg).le.trans hu',ha⟩

end QuadraticTwists.Arithmetic.Large
