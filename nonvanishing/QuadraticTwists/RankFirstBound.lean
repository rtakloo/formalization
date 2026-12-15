import QuadraticTwists.RankFirstTrace

/-! # Uniform arbitrary power saving for the differentiated first moment -/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankFirst
open Real Filter Finset Sieve Aggregate TraceError Joint.LogTilt.RankProfile
open MellinBounds SmoothMellin DiffTrace

set_option maxHeartbeats 500000 in
theorem uniform (L : Lau) (hs : GaussianShift) (hp : Petersson.Inputs)
    (hc : ∀ J, Functional.RealCoefficients J) (j : ℕ) {η A : ℝ}
    (hη : 0 < η) (hA : 0 < A) :
    ∃ W N : ℝ, 0 < W ∧ ∀ J : Instance, N ≤ K J → sign J.F J.D = (-1:ℂ)^j →
      ∀ r : ℕ, 0 < r → (J.D.q:ℝ)*r ≤ K J^(1-η) →
        |traceSingle J (value J j) r - firstDiagonal J j r| ≤ W*K J^(-A) := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((A+4)/(η/2))
  have hm0 : 0 < (m:ℝ) := lt_trans (by positivity) hm
  have hm' : A+4 ≤ η/2*(m:ℝ) := by
    rw [mul_comm]; exact ((div_lt_iff₀ (by positivity)).mp hm).le
  obtain ⟨C,N,hC,hp'⟩ := Petersson.estimates η A hη hA hp
  let D := max C (max (cap j * upperAt 0 2)
    (max (cap j * upperAt 0 (m+2)) (cap j * lowerAt 0 m)))
  have hb : C ≤ D := le_max_left _ _
  have hD := hC.trans hb
  have hd := zero_lt_one.trans_le hD
  have hz := Z_nonneg
  refine ⟨2*D^2*Z + 2*D,max N (max (exp 1) (4*(m:ℝ)+4)),by positivity,?_⟩
  intro J hk hsgn r hr hq
  have hk0 := zero_lt_one.trans (weight_gt J)
  obtain ⟨hn,h⟩ := max_le_iff.mp hk
  obtain ⟨he,hk'⟩ := max_le_iff.mp h
  have hp0 := conductor_ge J.D
  have ht : 1 ≤ T J :=
    (le_log_iff_exp_le (mul_pos hk0 (zero_lt_one.trans_le hp0))).mpr
      (he.trans (le_mul_of_one_le_right hk0.le hp0))
  have hell : K J = 2 * ell J := rfl
  have hk2 : 2 < K J := by linarith
  obtain ⟨hfull,hsmall⟩ := hp' J hn
  apply first_finite ht hk2 hη hm0 hm' hD ⟨hr,hq⟩
    (V := fun n => DiffTrace.weighted J (T J) j 2 n)
  refine ⟨afe J j ht hsgn hs L (hc J),FirstMoment.character _,?_,?_,?_,?_,?_⟩
  · intro n hn
    have hu := V_high J hs ht j 0 (m := 2) (by norm_num)
      (by push_cast; linarith) (Nat.cast_pos.mpr hn)
    rw [← mul_assoc] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right
      (show cap j * upperAt 0 2 ≤ D from (le_max_left _ _).trans (le_max_right _ _))
        (by positivity))
  · intro n hn
    have hu := V_high J hs ht j 0 (m := m+2) (by positivity)
      (by push_cast; linarith) (Nat.cast_pos.mpr hn)
    rw [← mul_assoc,pow_add,← mul_assoc] at hu
    rw [Real.rpow_natCast]
    exact hu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show cap j * upperAt 0 (m+2) ≤ D from
        ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
      (by positivity)) (by positivity))
  · intro n hn
    have hu := V_low J hs ht j 0 hm0 (by linarith) (Nat.cast_pos.mpr hn)
    rw [← mul_assoc] at hu
    rw [Real.rpow_natCast]
    exact hu.trans (mul_le_mul_of_nonneg_right (show cap j * lowerAt 0 m ≤ D from
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
      (by positivity))
  · intro l n hl hL hn
    exact (hfull l n hl hL hn).trans (mul_le_mul_of_nonneg_right hb (by positivity))
  · intro l n hl hn hw
    exact (hsmall l n hl hn hw).trans (mul_le_mul_of_nonneg_right hb (by positivity))

theorem first_bound (L : Lau) (hs : GaussianShift) (hp : Petersson.Inputs)
    (hc : ∀ J, Functional.RealCoefficients J) (j : ℕ) (J : ℕ → Instance)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hsgn : ∀ᶠ k in atTop, sign (J k).F (J k).D = (-1:ℂ)^j) :
    FirstBound J (fun k r => traceSingle (J k) (derivativeStat J j k) r -
      firstDiagonal (J k) j r) := by
  intro η hη
  obtain ⟨W,N,hW,h⟩ := uniform L hs hp hc j hη (show 0 < (4:ℝ) by norm_num)
  refine ⟨W,hW,?_⟩
  filter_upwards [hw.eventually (eventually_ge_atTop N),hsgn] with k hk hs'
  rw [← value_eq]
  exact h (J k) hk hs'

end QuadraticTwists.Arithmetic.RankFirst
