import QuadraticTwists.RankFirstAFE

/-! # First differentiated trace under pointwise Mellin and Petersson bounds
Adapted from TraceError.first_finite. A shift by two replaces the
absolute bound on the undifferentiated kernel in the small-index
range. Its n⁻² factor is retained through the tail summation.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankFirst
open Real Filter Finset Sieve Aggregate TraceError Joint.LogTilt.RankProfile

def Range (J : Instance) (η : ℝ) (r : ℕ) :=
  1 ≤ r ∧ (J.D.q:ℝ)*r ≤ K J ^ (1-η)

structure Data (J : Instance) (j : ℕ) (V : ℕ → ℝ) (η A M C : ℝ) : Prop where
  afe : ∀ i : Fin J.F.d, HasSum (fun n => coeffV J V n * eigen J.F i n) (value J j i)
  twist : ∀ n : ℕ, |alpha J.D n| ≤ 1
  bounded : ∀ n : ℕ, 0 < n → |V n| ≤ C * ((K J*J.D.q)/n)^2
  high : ∀ n : ℕ, 0 < n →
    |V n| ≤ C * ((K J*J.D.q)/n) ^ M * ((K J*J.D.q)/n)^2
  low : ∀ r : ℕ, 0 < r → |V r - DiffTrace.B J (T J) j r| ≤ C * ((r:ℝ)/(K J*J.D.q)) ^ M
  full : ∀ r n : ℕ, 1 ≤ (r:ℝ) → (r:ℝ) ≤ K J → 0 < n →
    |off J r n| ≤ C * √(n:ℝ)
  small : ∀ r n : ℕ, 1 ≤ (r:ℝ) → 0 < n → (r:ℝ)*n ≤ K J ^ (2-η/2) →
    |off J r n| ≤ C * K J ^ (-A-4)

variable {J : Instance} {j : ℕ} {r n : ℕ} {η A M C : ℝ} {V : ℕ → ℝ}

theorem first_ranges (hη : 0 < η) (hr : Range J η r) :
    (1:ℝ) ≤ r ∧ (r:ℝ) ≤ K J ∧ (J.D.q:ℝ) ≤ K J ∧
    (r:ℝ)/(K J * J.D.q) ≤ K J ^ (-η/2) := by
  have hk := weight_gt J
  have hk' : 0 < K J := by linarith
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr.1
  have hq := conductor_ge J.D
  have hq' : 0 < (J.D.q:ℝ) := by linarith
  have h₁ := (le_mul_of_one_le_left (Nat.cast_nonneg r) hq).trans hr.2
  have h₂ := (le_mul_of_one_le_right (Nat.cast_nonneg J.D.q) hr').trans hr.2
  have h₃ : K J ^ (1-η) ≤ K J := by
    apply (Real.rpow_le_rpow_of_exponent_le hk.le (show 1-η ≤ 1 by linarith)).trans_eq
    exact Real.rpow_one _
  refine ⟨hr',h₁.trans h₃,h₂.trans h₃,?_⟩
  calc
    _ ≤ K J ^ (1-η) / K J :=
      (div_le_div_of_nonneg_right h₁ (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) hk' (le_mul_of_one_le_right hk'.le hq))
    _ = K J ^ (-η) := by rw [← Real.rpow_sub_one hk'.ne', show 1-η-1 = -η by ring]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hk.le (by linarith)

theorem cutoff (hη : 0 < η) (hr : Range J η r) (hn : 0 < n)
    (hl : ¬ K J*J.D.q/n ≤ K J ^ (-η/2)) :
    (r:ℝ)*n ≤ K J ^ (2-η/2) ∧ (n:ℝ) ≤ (K J)^2 := by
  have hk := weight_gt J
  have hk' : 0 < K J := by linarith
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp : K J ^ (-η/2) * n ≤ K J*J.D.q :=
    ((lt_div_iff₀ hn').mp (lt_of_not_ge hl)).le
  have hsmall : (r:ℝ)*n ≤ K J ^ (2-η/2) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < K J ^ (-η/2))
    calc
      _ = K J ^ (-η/2)*n*r := by ring
      _ ≤ (K J*J.D.q)*r := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)
      _ ≤ K J * K J ^ (1-η) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hr.2 hk'.le
      _ = _ := by
        rw [mul_comm,← Real.rpow_add_one hk'.ne',← Real.rpow_add hk',
          show 1-η+1 = -η/2 + (2-η/2) by ring]
  refine ⟨hsmall,?_⟩
  have hr' := (first_ranges hη hr).1
  exact ((le_mul_of_one_le_left hn'.le hr').trans hsmall).trans
    ((Real.rpow_le_rpow_of_exponent_le hk.le (show 2-η/2 ≤ 2 by linarith)).trans_eq
      (Real.rpow_two _))

/-- A common summable majorant for the tail and the small-index range. -/
theorem majorant (hη : 0 < η) (hM : 0 < M) (hAM : A+4 ≤ η/2*M)
    (hC : 1 ≤ C) (hr : Range J η r) (H : Data J j V η A M C) (n : ℕ) :
    |coeffV J V n * off J r n| ≤ (2*C^2*K J ^ (-A))*decay n := by
  by_cases hn : n = 0
  · simp [hn,coeffV,alpha,decay]
  have hn' := Nat.pos_of_ne_zero hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hn0 : 0 < (n:ℝ) := by linarith
  have hc : 0 < C := by linarith
  have hk := weight_gt J
  have hk' : 0 < K J := by linarith
  obtain ⟨hr1,hrk,hqk,_⟩ := first_ranges hη hr
  have h₀ : K J ^ (-A-4) * (K J)^4 = K J ^ (-A) := by
    rw [show (-A-4:ℝ) = -A - (↑(4:ℕ):ℝ) by norm_num, Real.rpow_sub_natCast hk'.ne']
    field_simp
  have hmain : |V n| * |off J r n| ≤
      C^2*K J ^ (-A-4) * ((K J)^4/(n:ℝ)^2) * √(n:ℝ) := by
    have hq := mul_le_mul_of_nonneg_left hqk hk'.le
    have ht : (K J * J.D.q / n)^2 ≤ (K J)^4/(n:ℝ)^2 := by
      rw [div_pow]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (pow_le_pow_left₀ (by positivity) hq 2).trans_eq (by ring)
    by_cases h : K J*J.D.q/n ≤ K J ^ (-η/2)
    · have hw := (H.high n hn').trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (pow_loss hM hAM (by positivity) h) hc.le)
          ht (by positivity) (by positivity))
      exact (mul_le_mul hw (H.full r n hr1 hrk hn') (abs_nonneg _) (by positivity)).trans_eq
        (by ring)
    · obtain ⟨hrs,_⟩ := cutoff hη hr hn' h
      have hw := (H.bounded n hn').trans (mul_le_mul_of_nonneg_left ht hc.le)
      apply le_trans _ (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hn1))
      exact (mul_le_mul hw (H.small r n hr1 hn' hrs) (abs_nonneg _) (by positivity)).trans_eq
        (by ring)
  rw [coeffV,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
  have hδ : 2 * |alpha J.D n| ≤ 2 := mul_le_of_le_one_right (by norm_num) (H.twist n)
  apply (mul_le_mul hδ hmain (by positivity) (by norm_num)).trans_eq
  unfold decay
  rw [← h₀]
  have hs : 0 < √(n:ℝ) := by positivity
  field_simp
  ring_nf
  rw [Real.sq_sqrt hn0.le]
  ring

theorem first_series (H : Data J j V η A M C) (r : ℕ) :
    HasSum (fun n => coeffV J V n * trace J r n)
      (mean J.F (fun i => eigen J.F i r * value J j i)) := by
  have hs := hasSum_sum (s := (univ : Finset (Fin J.F.d)))
    (f := fun i n => weight J.F i * (eigen J.F i r * (coeffV J V n * eigen J.F i n)))
    (a := fun i => weight J.F i * (eigen J.F i r * value J j i))
    (fun i _ => ((H.afe i).mul_left (eigen J.F i r)).mul_left (weight J.F i))
  convert hs using 1
  funext n
  unfold trace mean
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem twisted_tail (hη : 0 < η) (hM : 0 < M) (hAM : A+4 ≤ η/2*M)
    (hC : 1 ≤ C) (hr : Range J η r) (H : Data J j V η A M C) :
    |mean J.F (fun i => eigen J.F i r * value J j i) - coeffV J V r| ≤
    2*C^2*K J ^ (-A) * Z := by
  have hs := (first_series H r).sub (hasSum_ite_eq r (coeffV J V r))
  apply series_majorant hs
  intro n
  have hh := majorant hη hM hAM hC hr H n
  rw [off,mul_sub] at hh
  by_cases e : n = r
  · simpa [e] using hh
  · simpa [e] using hh


theorem first_finite (hT : 1 ≤ T J) (hk2 : 2 < K J) (hη : 0 < η) (hM : 0 < M) (hAM : A+4 ≤ η/2*M)
    (hC : 1 ≤ C) (hr : Range J η r) (H : Data J j V η A M C) :
    |traceSingle J (value J j) r - firstDiagonal J j r| ≤ (2*C^2*Z + 2*C) * K J ^ (-A) := by
  have ht := twisted_tail hη hM hAM hC hr H
  have hk := weight_gt J
  have hk' : 0 < K J := by linarith
  have hc : 0 < C := by linarith
  have hd : |coeffV J V r - firstDiagonal J j r| ≤ 2*C * K J ^ (-A) := by
    have hp := pow_loss hM hAM (by positivity) (first_ranges hη hr).2.2.2
    have hv := (H.low r hr.1).trans (mul_le_mul_of_nonneg_left
      (hp.trans (Real.rpow_le_rpow_of_exponent_le hk.le
        (show -A-4 ≤ -A by linarith))) hc.le)
    rw [show coeffV J V r - firstDiagonal J j r = 2*alpha J.D r*(V r - DiffTrace.B J (T J) j r) by
      rw [firstDiagonal,← DiffTrace.B_eq J hT hk2,coordLog,
        mul_div_cancel₀ _ (by linarith : T J ≠ 0),Real.exp_log (by exact_mod_cast hr.1 : 0 < (r:ℝ))]
      unfold coeffV; ring]
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hδ : 2 * |alpha J.D r| ≤ 2 := mul_le_of_le_one_right (by norm_num) (H.twist r)
    exact (mul_le_mul hδ hv (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  unfold traceSingle
  apply (abs_sub_le _ (coeffV J V r) _).trans
  exact (add_le_add ht hd).trans_eq (by ring)

end QuadraticTwists.Arithmetic.RankFirst
