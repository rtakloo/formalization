import QuadraticTwists.DetectorWalk

/-! # Detector means and Gram entries uniformly below the first detector prime -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.ShortGaussian
open Sieve TraceError Transfer PrimeMoment Finset Filter Topology Real Gaussian Projection DetectorIndex

variable (J : ℕ → Instance) (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)

include H hw

variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

theorem small_first : SmallTrace J (fun k => U (J k)) (fun _ => 0) := by
  obtain ⟨C,K₀,_,he⟩ := detector_mean_uniform H
  filter_upwards [hw.eventually (eventually_ge_atTop K₀),hw.eventually (eventually_ge_atTop C)]
    with k hk hc
  intro s hs hr
  rw [ite_self,sub_zero]
  have hp := zero_lt_one.trans (weight_gt (J k))
  refine (he _ hk s hs hr).trans ((mul_le_mul_of_nonneg_right hc
    (by positivity : 0 ≤ K (J k) ^ (-(3:ℝ)))).trans_eq ?_)
  rw [show -(2:ℝ) = 1 + (-3) by norm_num,Real.rpow_add hp,Real.rpow_one]

include hh

theorem small_second (D E : ℕ → Twist) :
    SmallTrace J (fun k i => UAt (J k) (D k) i * UAt (J k) (E k) i)
      (fun k => scalar (J k) (D k) (E k)) := by
  obtain ⟨K₀,hg⟩ := detector_gram_range H hh (1/2) 12 (by norm_num) (by norm_num)
  filter_upwards [hw.eventually (eventually_ge_atTop K₀)] with k hk
  intro s hs hsx
  let I := J k
  have hK := weight_gt I
  have hp := zero_lt_one.trans hK
  have hX := one_lt_rpow hK (show 0 < dl.a by linarith only [dl.pos,dl.lt])
  have hle : K I ^ dl.a ≤ K I := rpow_le_self_of_one_le hK.le (by linarith only [dl.pos,dl.lt])
  simp_rw [detector_expansion,scalar_expansion]
  apply (sum_error _ hX (D k) (E k) s I.F (ε := K I ^ (-(12:ℝ))) (by positivity) ?_).trans
  · calc
      _ ≤ (K I)^2 * ((K I)^2 * K I ^ (-(12:ℝ))) := by gcongr
      _ = K I ^ (-(8:ℝ)) := by
        rw [← Real.rpow_natCast,← Real.rpow_add hp,← Real.rpow_add hp]
        norm_num
      _ ≤ _ := rpow_le_rpow_of_exponent_le hK.le (by norm_num)
  · intro a ha b hb
    obtain ⟨hma,hla⟩ := range_bound hX ha
    obtain ⟨hmb,hlb⟩ := range_bound hX hb
    refine hg I hk _ _ _ hs hma hmb ?_ (DetectorIndex.coprime hX hs hsx ha)
      (DetectorIndex.coprime hX hs hsx hb)
    have hx : (s:ℝ) ≤ (K I ^ dl.a) ^ (1/100:ℝ) := hsx.le
    refine (mul_le_mul (mul_le_mul hx hla (by positivity) (by positivity)) hlb
      (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_mul hp.le,← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp,
      ← Real.rpow_add hp]
    exact rpow_le_rpow_of_exponent_le hK.le (by norm_num; linarith only [dl.pos,dl.lt])

end QuadraticTwists.Arithmetic.Joint.ShortGaussian
