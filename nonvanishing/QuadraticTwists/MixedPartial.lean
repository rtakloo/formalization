import QuadraticTwists.MixedCharacter

/-! # Weighted estimates from fixed-modulus Davenport cancellation in §12 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.MixedInput
open Real Finset Filter Topology MixedSeries

def scale (n : ℕ) := 1 + log ((n:ℝ)+1)
def weight (b : ℝ) (n : ℕ) := (1+b*log ((n:ℝ)+1)) / ((n:ℝ)+1)
def prefixSum (m : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, m (i+1)
def weighted (m : ℕ → ℝ) (b : ℝ) (n : ℕ) := ∑ i ∈ range n, m (i+1)*weight b i

def Cancellation (m : ℕ → ℝ) (C : ℝ) :=
  ∀ n : ℕ, |prefixSum m n| ≤ C * (n:ℝ) / scale n ^ 3

/-- Fixed exponent 3 of Davenport's estimate for bounded periodic twists. -/
def Davenport : Prop :=
  ∀ (q : ℕ) (_ : 0 < q) (v : ℕ → ℝ), (∀ n, v (q+n) = v n) → (∀ n, |v n| ≤ 1) →
    ∃ C : ℝ, 0 < C ∧ Cancellation (fun n => (ArithmeticFunction.moebius n : ℝ) * v n) C

theorem scale_one (n : ℕ) : 1 ≤ scale n :=
  le_add_of_nonneg_right (log_nonneg (by simp))

theorem scale_pos (n : ℕ) : 0 < scale n := zero_lt_one.trans_le (scale_one n)

theorem scale_mono : Monotone scale := by
  intro i j hij
  unfold scale
  gcongr

theorem increment (n : ℕ) :
    1 / ((n:ℝ)+1+1) ≤ log ((n:ℝ)+1+1) - log ((n:ℝ)+1) ∧
    log ((n:ℝ)+1+1) - log ((n:ℝ)+1) ≤ 1 / ((n:ℝ)+1) := by
  rw [← log_div (by positivity) (by positivity)]
  have h : 0 < ((n:ℝ)+1+1)/((n:ℝ)+1) := by positivity
  refine ⟨le_trans ?_ (one_sub_inv_le_log_of_pos h), (log_le_sub_one_of_pos h).trans ?_⟩
  · rw [inv_div]
    exact le_of_eq (by field_simp)
  · exact le_of_eq (by field_simp)

theorem scale_diff (n : ℕ) :
    1 / (((n:ℝ)+1+1)*scale (n+1)^2) ≤ 1/scale n - 1/scale (n+1) := by
  have h := scale_pos n
  have h' := scale_pos (n+1)
  have hd : 1/((n:ℝ)+1+1) ≤ scale (n+1) - scale n := by
    simpa [scale] using (increment n).1
  have hh := scale_mono (Nat.le_succ n)
  calc
    _ = (1/((n:ℝ)+1+1)) / scale (n+1)^2 := by field_simp
    _ ≤ (scale (n+1) - scale n) / (scale n * scale (n+1)) := by
      rw [sq]
      exact (div_le_div_of_nonneg_right hd (by positivity)).trans
        (div_le_div_of_nonneg_left (sub_nonneg.mpr hh) (by positivity)
          (mul_le_mul_of_nonneg_right hh h'.le))
    _ = _ := by field_simp

theorem weight_diff {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (n : ℕ) :
    |weight b n - weight b (n+1)| ≤ scale (n+1) / (((n:ℝ)+1)*((n:ℝ)+1+1)) := by
  have hn : 0 ≤ log ((n:ℝ)+1) := log_nonneg (by simp)
  have hu := (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp (increment n).2
  have hd := mul_le_mul_of_nonneg_left hu hb
  have hi := mul_nonneg hb hn
  have hm := mul_le_of_le_one_left hn hb'
  have hl := mul_nonneg (mul_nonneg hb (sub_nonneg.mpr
    (log_le_log (by positivity : 0 < (n:ℝ)+1) (by linarith : (n:ℝ)+1 ≤ n+1+1))))
    (by positivity : 0 ≤ (n:ℝ)+1)
  have ht := scale_mono (Nat.le_succ n)
  unfold weight scale at *
  push_cast at *
  rw [abs_of_nonneg]
  · field_simp
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [ht,hm,hl]
  · rw [sub_nonneg,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hd,hi,hb']

def corrected (m : ℕ → ℝ) (b : ℝ) (n : ℕ) := weighted m b n - prefixSum m n * weight b n

variable {C b : ℝ} {m : ℕ → ℝ} (hC : 0 < C) (hm : Cancellation m C)
    (hb : 0 ≤ b) (hb' : b ≤ 1)
include hC hm hb hb'

theorem endpoint (n : ℕ) : |prefixSum m n * weight b n| ≤ C/scale n := by
  have h := scale_pos n
  have hl := log_nonneg (by simp : 1 ≤ (n:ℝ)+1)
  have hw : |weight b n| ≤ scale n / ((n:ℝ)+1) := by
    rw [abs_of_nonneg (by unfold weight; positivity)]
    exact div_le_div_of_nonneg_right
      (add_le_add_left (mul_le_of_le_one_left hl hb') _) (by positivity)
  rw [abs_mul]
  apply (mul_le_mul (hm n) hw (abs_nonneg _) (by positivity)).trans
  calc
    _ = C/scale n * (((n:ℝ)/((n:ℝ)+1)) / scale n) := by field_simp; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      ((div_le_one h).mpr ((div_le_one (by positivity)).mpr (by linarith) |>.trans (scale_one n)))

theorem step (n : ℕ) :
    |corrected m b (n+1) - corrected m b n| ≤ C/scale n - C/scale (n+1) := by
  have h : corrected m b (n+1) - corrected m b n =
      prefixSum m (n+1) * (weight b n - weight b (n+1)) := by
    unfold corrected weighted prefixSum
    rw [sum_range_succ,sum_range_succ]
    ring
  have ht := scale_pos (n+1)
  rw [h,abs_mul]
  apply (mul_le_mul (hm (n+1)) (weight_diff hb hb' n) (abs_nonneg _) (by positivity)).trans
  calc
    _ = C * (1 / (((n:ℝ)+1+1)*scale (n+1)^2)) := by push_cast; field_simp; ring
    _ ≤ C * (1/scale n - 1/scale (n+1)) := mul_le_mul_of_nonneg_left (scale_diff n) hC.le
    _ = _ := by ring

theorem finite_difference {n k : ℕ} (hn : n ≤ k) :
    |weighted m b k - weighted m b n| ≤ 2*C/scale n := by
  have h : |corrected m b k - corrected m b n| ≤ C/scale n - C/scale k := by
    induction k,hn using Nat.le_induction with
    | base => simp
    | succ k _ ih =>
      exact (abs_sub_le _ (corrected m b k) _).trans
        ((add_le_add (step hC hm hb hb' k) ih).trans_eq (by ring))
  have hx := endpoint hC hm hb hb' n
  have hy := endpoint hC hm hb hb' k
  unfold corrected at h
  rw [abs_le] at h hx hy ⊢
  rw [mul_div_assoc]
  constructor <;> linarith

theorem weighted_bound (n : ℕ) : |weighted m b n| ≤ 2*C := by
  have h := finite_difference hC hm hb hb' (Nat.zero_le n)
  simpa [weighted,scale] using h

theorem weighted_limit :
    ∃ V : ℝ, Tendsto (weighted m b) atTop (𝓝 V) ∧
      ∀ n, |weighted m b n - V| ≤ 2*C/scale n := by
  have ht : Tendsto (fun n => 2*C/scale n) atTop (𝓝 0) := by
    have h : Tendsto scale atTop atTop := by
      exact tendsto_atTop_mono (fun n => le_add_of_nonneg_left zero_le_one)
        (Real.tendsto_log_atTop.comp (tendsto_atTop_mono
          (fun n : ℕ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop))
    exact tendsto_const_nhds.div_atTop h
  have hc : CauchySeq (weighted m b) := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨N,hN⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    refine ⟨N,fun n hn => ?_⟩
    rw [Real.dist_eq]
    exact (finite_difference hC hm hb hb' hn).trans_lt hN
  obtain ⟨V,hV⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨V,hV,fun n => ?_⟩
  rw [abs_sub_comm]
  apply le_of_tendsto (hV.sub_const _).abs
  filter_upwards [eventually_ge_atTop n] with k hk using finite_difference hC hm hb hb' hk

omit hC hm hb hb' in
theorem unweighted (m : ℕ → ℝ) (x : ℝ) :
    summatory m x = weighted m 0 ⌊x⌋₊ := by
  rw [summatory,cut,← MixedDiagonal.shift]
  simp [weighted,weight,div_eq_mul_inv]

omit hC hm hb hb' in
theorem logarithmic (m : ℕ → ℝ) (x : ℝ) :
    logPrefix m x = weighted m 1 ⌊x⌋₊ - weighted m 0 ⌊x⌋₊ := by
  rw [logPrefix,cut,← MixedDiagonal.shift,weighted,weighted,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [weight,Nat.cast_add,Nat.cast_one]
  ring

omit hb hb' in
theorem signed_estimates :
    ∃ V : ℝ, Tendsto (summatory m) atTop (𝓝 V) ∧
      (∀ x, |summatory m x| ≤ 2*C) ∧
      (∀ x, 1 ≤ x → |log x * (summatory m x - V)| ≤ 2*C) ∧
      (∀ x, |logPrefix m x| ≤ 4*C) := by
  obtain ⟨V,hV,h⟩ := weighted_limit hC hm (le_refl 0) zero_le_one
  refine ⟨V,?_,?_,?_,?_⟩
  · exact (hV.comp tendsto_nat_floor_atTop).congr fun x => (unweighted _ _).symm
  · intro x
    rw [unweighted]
    exact weighted_bound hC hm le_rfl zero_le_one _
  · intro x hx
    have hl : log x ≤ scale ⌊x⌋₊ := (log_le_log (by linarith) (Nat.lt_floor_add_one x).le).trans
      (le_add_of_nonneg_left zero_le_one)
    rw [abs_mul,abs_of_nonneg (log_nonneg hx),unweighted]
    exact (mul_le_mul hl (h _) (abs_nonneg _) (scale_pos _).le).trans_eq
      (mul_div_cancel₀ _ (scale_pos _).ne')
  · intro x
    rw [logarithmic]
    exact (abs_sub _ _).trans ((add_le_add (weighted_bound hC hm zero_le_one le_rfl _)
      (weighted_bound hC hm le_rfl zero_le_one _)).trans_eq (by ring))

end QuadraticTwists.Arithmetic.MixedInput
