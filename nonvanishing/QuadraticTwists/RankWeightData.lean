import QuadraticTwists.RankFirstBound

/-!
# The differentiated weight as a datum of the trace

`RankFirst.uniform` builds the record `RankFirst.Data` for the
differentiated weight inside its proof.  The mixed trace of §21.1 needs
two such records, for the two orders of the statistics, with one common
constant.  Here the construction is isolated and made monotone in the
constant, so that the two orders can be put on a common footing.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankWeightData
open Real Filter Finset Sieve TraceError Joint.LogTilt.RankProfile
open MellinBounds SmoothMellin DiffTrace
open Arithmetic.RankFirst

/-- **The record is monotone in its constant.** -/
theorem mono {J : Instance} {j : ℕ} {V : ℕ → ℝ} {η A M C C' : ℝ} (hC : C ≤ C')
    (d : Data J j V η A M C) : Data J j V η A M C' := by
  have hk0 := zero_lt_one.trans (weight_gt J)
  have hq : 0 < (J.D.q:ℝ) := by
    have := conductor_ge J.D; linarith
  refine ⟨d.afe,d.twist,?_,?_,?_,?_,?_⟩
  · intro n hn
    exact (d.bounded n hn).trans (mul_le_mul_of_nonneg_right hC (by positivity))
  · intro n hn
    have h : (0:ℝ) < (n:ℝ) := Nat.cast_pos.mpr hn
    refine (d.high n hn).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC
      (Real.rpow_nonneg (by positivity) M)) (by positivity))
  · intro r hr
    refine (d.low r hr).trans (mul_le_mul_of_nonneg_right hC ?_)
    have h : (0:ℝ) ≤ (r:ℝ)/(K J * J.D.q) := by positivity
    positivity
  · intro r n hr hrk hn
    exact (d.full r n hr hrk hn).trans (mul_le_mul_of_nonneg_right hC (by positivity))
  · intro r n hr hn hw
    exact (d.small r n hr hn hw).trans (mul_le_mul_of_nonneg_right hC (by positivity))

/-- **The differentiated weight of order `j` is a datum of the trace**,
with a constant and a threshold that depend only on the order and on the
two exponents. -/
theorem data (L : Lau) (hs : GaussianShift) (hp : Petersson.Inputs)
    (hc : ∀ J, Functional.RealCoefficients J) (j : ℕ) {η A : ℝ}
    (hη : 0 < η) (hA : 0 < A) {m : ℕ} (hm0 : 0 < (m:ℝ)) (hm' : A+4 ≤ η/2*(m:ℝ)) :
    ∃ C N : ℝ, 1 ≤ C ∧ 0 < N ∧ ∀ J : Instance, N ≤ K J → sign J.F J.D = (-1:ℂ)^j →
      Data J j (fun n => DiffTrace.weighted J (T J) j 2 n) η A (m:ℝ) C := by
  obtain ⟨C,N,hC,hp'⟩ := Petersson.estimates η A hη hA hp
  let D := max C (max (cap j * upperAt 0 2)
    (max (cap j * upperAt 0 (m+2)) (cap j * lowerAt 0 m)))
  have hb : C ≤ D := le_max_left _ _
  have hD := hC.trans hb
  refine ⟨D,max N (max (exp 1) (4*(m:ℝ)+4)),hD,
    lt_of_lt_of_le (exp_pos 1) (le_max_of_le_right (le_max_left _ _)),?_⟩
  intro J hk hsgn
  have hk0 := zero_lt_one.trans (weight_gt J)
  obtain ⟨hn,h⟩ := max_le_iff.mp hk
  obtain ⟨he,hk'⟩ := max_le_iff.mp h
  have hp0 := conductor_ge J.D
  have ht : 1 ≤ T J :=
    (le_log_iff_exp_le (mul_pos hk0 (zero_lt_one.trans_le hp0))).mpr
      (he.trans (le_mul_of_one_le_right hk0.le hp0))
  have hell : K J = 2 * ell J := rfl
  obtain ⟨hfull,hsmall⟩ := hp' J hn
  refine ⟨afe J j ht hsgn hs L (hc J),FirstMoment.character _,?_,?_,?_,?_,?_⟩
  · intro n hn'
    have hu := V_high J hs ht j 0 (m := 2) (by norm_num)
      (by push_cast; linarith) (Nat.cast_pos.mpr hn')
    rw [← mul_assoc] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right
      (show cap j * upperAt 0 2 ≤ D from (le_max_left _ _).trans (le_max_right _ _))
        (by positivity))
  · intro n hn'
    have hu := V_high J hs ht j 0 (m := m+2) (by positivity)
      (by push_cast; linarith) (Nat.cast_pos.mpr hn')
    rw [← mul_assoc,pow_add,← mul_assoc] at hu
    rw [Real.rpow_natCast]
    exact hu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show cap j * upperAt 0 (m+2) ≤ D from
        ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
      (by positivity)) (by positivity))
  · intro n hn'
    have hu := V_low J hs ht j 0 hm0 (by linarith) (Nat.cast_pos.mpr hn')
    rw [← mul_assoc] at hu
    rw [Real.rpow_natCast]
    exact hu.trans (mul_le_mul_of_nonneg_right (show cap j * lowerAt 0 m ≤ D from
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
      (by positivity))
  · intro l n hl hL hn'
    exact (hfull l n hl hL hn').trans (mul_le_mul_of_nonneg_right hb (by positivity))
  · intro l n hl hn' hw
    exact (hsmall l n hl hn' hw).trans (mul_le_mul_of_nonneg_right hb (by positivity))

/-- **Two orders on a common footing.** -/
theorem data_pair (L : Lau) (hs : GaussianShift) (hp : Petersson.Inputs)
    (hc : ∀ J, Functional.RealCoefficients J) (j k : ℕ) {η A : ℝ}
    (hη : 0 < η) (hA : 0 < A) {m : ℕ} (hm0 : 0 < (m:ℝ)) (hm' : A+4 ≤ η/2*(m:ℝ)) :
    ∃ C N : ℝ, 1 ≤ C ∧ 0 < N ∧ ∀ J : Instance, N ≤ K J →
      sign J.F J.D = (-1:ℂ)^j → sign J.F J.D = (-1:ℂ)^k →
      Data J j (fun n => DiffTrace.weighted J (T J) j 2 n) η A (m:ℝ) C ∧
      Data J k (fun n => DiffTrace.weighted J (T J) k 2 n) η A (m:ℝ) C := by
  obtain ⟨C₁,N₁,hC₁,hN₁,h₁⟩ := data L hs hp hc j hη hA hm0 hm'
  obtain ⟨C₂,N₂,hC₂,hN₂,h₂⟩ := data L hs hp hc k hη hA hm0 hm'
  refine ⟨max C₁ C₂,max N₁ N₂,le_trans hC₁ (le_max_left _ _),lt_of_lt_of_le hN₁ (le_max_left _ _),
    fun J hk hj hkk => ?_⟩
  obtain ⟨ha,hb⟩ := max_le_iff.mp hk
  exact ⟨mono (le_max_left _ _) (h₁ J ha hj),mono (le_max_right _ _) (h₂ J hb hkk)⟩

end QuadraticTwists.Arithmetic.RankWeightData
