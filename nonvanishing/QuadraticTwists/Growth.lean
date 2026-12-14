import QuadraticTwists.PrimeSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform growth of the normalizing factors in §§10 and 12

We turn the bounds in (10.1) into the two relative estimates required
by the prime-sum argument. The conductor can move with the weight.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Growth
open Filter Topology Finset Real
open PrimeSum Sieve

theorem logQ_le (B : Box) :
    logQ B.support B.X ≤ ∑ p ∈ forbidden B.J B.P, log p := by
  unfold logQ
  apply sum_le_sum_of_subset_of_nonneg
  · intro p h
    obtain ⟨hp,hs⟩ := mem_sdiff.mp h
    by_contra hf
    exact hs (mem_sdiff.mpr ⟨hp,hf⟩)
  · exact fun p _ _ => log_natCast_nonneg p

theorem logQ_nonneg (B : Box) : 0 ≤ logQ B.support B.X :=
  sum_nonneg fun p _ => log_natCast_nonneg p

theorem cubic_log :
    Tendsto (fun x : ℝ => (log x)^3/x) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (↑(3:ℕ) : ℝ) (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
  simpa only [Real.rpow_natCast,Real.rpow_one] using h

theorem moving_log {u x : ℕ → ℝ} {T : ℝ} (hT : 0 < T) (hx : Tendsto x atTop atTop)
    (hu : ∀ᶠ k in atTop, 1 ≤ u k ∧ u k ≤ T*x k) :
    Tendsto (fun k => (1+log (u k))^3/x k) atTop (𝓝 0) := by
  let c := exp 1 * T
  have hc : 0 < c := by unfold c; positivity
  have ht : Tendsto (fun k => c*((log (c*x k))^3/(c*x k))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      (cubic_log.comp (hx.const_mul_atTop hc)).const_mul c
  apply squeeze_zero_norm' _ ht
  filter_upwards [hu,hx.eventually (eventually_gt_atTop 0)] with k hk hx'
  have hl := log_nonneg hk.1
  have hlog : 1 + log (u k) ≤ log (c*x k) := by
    unfold c
    rw [mul_assoc,log_mul (exp_pos _).ne' (by positivity),Real.log_exp]
    exact add_le_add_left (log_le_log (zero_lt_one.trans_le hk.1) hk.2) _
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (1+log (u k))^3/x k)]
  apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlog 3) hx'.le).trans_eq
  field_simp
  ring

def bound (M D : ℝ) :=
  16*(1+D)*Aggregate.Z + 2*D*(1+M) + M^2 + (2*M+1)*(1+M) + 2*(1+M+1)

theorem cost {M D u : ℝ} (B : Box) (hm : Mertens M) (hD : 0 ≤ D)
    (hu : 1 ≤ u) (hq : logQ B.support B.X ≤ u) :
    0 ≤ errorFactor B M (D*(1+log u)^2) ∧
    errorFactor B M (D*(1+log u)^2) ≤ bound M D * (1+log u)^2 := by
  have hm' := hm.1
  have hz := Aggregate.Z_nonneg
  have hr := logQ_nonneg B
  have hl := log_nonneg hu
  have hq' := log_nonneg (by linarith : 1 ≤ 1+logQ B.support B.X)
  have h1 : 1 ≤ (1+log u)^2 := one_le_pow₀ (by linarith)
  have h2 : log (1+logQ B.support B.X) ≤ (1+log u)^2 := by
    apply (log_le_log (by positivity) (show 1+logQ B.support B.X ≤ 2*u by linarith)).trans
    rw [log_mul (by norm_num) (by linarith : u ≠ 0)]
    nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  unfold errorFactor bound
  refine ⟨by positivity,?_⟩
  linarith only [h1,h2,mul_le_mul_of_nonneg_left h1 hz,
    mul_le_mul_of_nonneg_left h1 (sq_nonneg M),
    mul_le_mul_of_nonneg_left h1 hm',
    mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2*M+1)*(1+M))]


/-- Compare the cubic logarithmic loss to the leading term, keeping
the reciprocal local factor. -/
theorem compare {u C a : ℝ} (J : Instance) (P : Finset ℕ)
    (hu : 1 ≤ u) (hC : 0 < C) (ha : 0 < a)
    (hc : 1/(C*(1+log u)) ≤ (box J P a).c) :
    0 < (box J P a).c * log (box J P a).X ∧
    (1+log u)^2 / ((box J P a).c * log (box J P a).X) ≤
      C/a * ((1+log u)^3 / log (K J)) := by
  have hk := weight_gt J
  have hl := log_nonneg hu
  have h := log_pos hk
  have hc' : 0 < (box J P a).c := lt_of_lt_of_le (by positivity) hc
  rw [show (box J P a).X = K J^a by rfl,log_rpow (zero_lt_one.trans hk)]
  refine ⟨by positivity,?_⟩
  have hd := mul_le_mul_of_nonneg_right hc (show 0 ≤ a*log (K J) by positivity)
  apply (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hd).trans_eq
  field_simp
  ring

/-- Divide first by the main term, then by the actual normalizer.
The comparison holds even when u has bounded subsequences. -/
theorem switch_denominator {B : ℕ → Box} {D : ℝ} {u : ℕ → ℝ}
    (hx : ∀ᶠ k in atTop, 1 ≤ (B k).X)
    (h : ∀ᶠ k in atTop, Harmonic (B k) (D*(1+log (u k))^2))
    (hp : ∀ᶠ k in atTop, 0 < (B k).c * log (B k).X)
    (he : Tendsto (fun k => (1+log (u k))^2 / ((B k).c * log (B k).X)) atTop (𝓝 0)) :
    Tendsto (fun k => (1+log (u k))^2 / (B k).normalizer) atTop (𝓝 0) := by
  let d := fun k => (B k).c * log (B k).X
  have h₁ : Tendsto (fun k => (B k).normalizer / d k - 1) atTop (𝓝 0) := by
    have h₀ := he.const_mul D
    rw [mul_zero] at h₀
    apply squeeze_zero_norm' _ h₀
    filter_upwards [h,hx,hp] with k hk hk' hk''
    have hd : 0 < d k := hk''
    rw [Real.norm_eq_abs, div_sub_one hd.ne',abs_div,abs_of_pos hd,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hk _ hk' le_rfl) hd.le
  have h₂ : Tendsto (fun k => (B k).normalizer / d k) atTop (𝓝 1) := by
    simpa only [sub_add_cancel,zero_add] using h₁.add_const 1
  have h₃ := he.div h₂ one_ne_zero
  rw [zero_div] at h₃
  apply h₃.congr'
  filter_upwards [hp] with k hk
  exact div_div_div_cancel_right₀ hk.ne' _ _

theorem normalization {M C D T : ℝ} (hm : Mertens M)
    (J : ℕ → Instance) (P : Finset ℕ) {a : ℝ} (ha : 0 < a) (u : ℕ → ℝ)
    (hC : 0 < C) (hD : 0 ≤ D) (hT : 0 < T)
    (hk : Tendsto (fun j => K (J j)) atTop atTop)
    (hu : ∀ᶠ k in atTop, 1 ≤ u k ∧ u k ≤ T*log (K (J k)) ∧
      logQ (box (J k) P a).support (box (J k) P a).X ≤ u k)
    (h : ∀ᶠ k in atTop, Harmonic (box (J k) P a) (D*(1+log (u k))^2) ∧
      1/(C*(1+log (u k))) ≤ (box (J k) P a).c) :
    Tendsto (fun k => (box (J k) P a).sizeRatio) atTop (𝓝 (1/a)) ∧
    Tendsto (fun k => (box (J k) P a).logRatio) atTop (𝓝 1) := by
  let F := fun k => box (J k) P a
  have ht := moving_log (u := u) hT (Real.tendsto_log_atTop.comp hk)
    (hu.mono fun _ h => ⟨h.1,h.2.1⟩)
  have hc : ∀ᶠ k in atTop,
      0 < (F k).c * log (F k).X ∧
      (1+log (u k))^2 / ((F k).c * log (F k).X) ≤ C/a*((1+log (u k))^3/log (K (J k))) := by
    filter_upwards [h,hu] with k hk' huk
    exact compare (J k) P huk.1 hC ha hk'.2
  have he : Tendsto (fun k => (1+log (u k))^2 / ((F k).c * log (F k).X)) atTop (𝓝 0) := by
    have hh := ht.const_mul (C/a)
    rw [mul_zero] at hh
    apply squeeze_zero_norm' _ hh
    filter_upwards [hc] with k hck
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sq_nonneg _) hck.1.le)]
    exact hck.2
  have hw := h.mono fun _ hk' => hk'.1
  have hf := switch_denominator (B := F) (Eventually.of_forall fun k => valid _ _ ha)
    hw (hc.mono fun _ hck => hck.1) he
  refine on_sequence hm J P ha (fun k => D*(1+log (u k))^2) hk hw ?_ ?_
  · simpa only [F,mul_div_assoc,mul_zero] using hf.const_mul D
  · have hq := hf.const_mul (bound M D)
    rw [mul_zero] at hq
    apply squeeze_zero_norm' _ hq
    filter_upwards [hu] with k huk
    have hi := cost (F k) hm hD huk.1 huk.2.2
    have hn := (F k).normalizer_pos (valid _ _ ha)
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg hi.1 hn.le),← mul_div_assoc]
    exact div_le_div_of_nonneg_right hi.2 hn.le


end QuadraticTwists.Arithmetic.Growth
