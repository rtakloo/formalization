import QuadraticTwists.TiltBounds
import QuadraticTwists.TiltMarkov
import QuadraticTwists.Linear

/-! # Exceptional probabilities for a tapered mollifier

A common moment constant gives a bound that tends to zero as the
weight tends to infinity. The local factor is not included here.
-/
noncomputable section
namespace QuadraticTwists.Typical
open Arithmetic Arithmetic.Sieve Arithmetic.TraceError Real Filter Topology Finset

/-- The total mass of the original harmonic law is eventually at least
one half. The factor two thus suffices to normalize each nonnegative test. -/
theorem harmonic_average_le (F : Population) (f : Fin F.d → ℝ)
    (hω : ∀ i, 0 < weight F i) (ht : 1/2 ≤ Transfer.total F 1) (hf : ∀ i, 0 ≤ f i) :
    (Transfer.tilted F 1 hω).avg f ≤ 2 * mean F f := by
  let ν := Transfer.tilted F 1 hω
  have h : Transfer.total F 1 * ν.avg f = mean F f := by
    unfold Law.avg ν mean
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_assoc,Transfer.scaled,Transfer.raw_one]
  rw [← h,← mul_assoc]
  exact le_mul_of_one_le_left (sum_nonneg fun i _ => mul_nonneg (ν.nonneg i) (hf i))
    (by linarith)

theorem tail_scalar {R t : ℝ} (hr : 1 ≤ R) (ht : 0 < t) (C : ℝ) :
    2*(C*R)/(t*R)^2 + 2*(C*exp ((3+2*t)*R))/exp ((3+4*t)*R) =
      (2*C/t^2)*R⁻¹ + 2*C*exp ((-2*t)*R) := by
  have hr' := zero_lt_one.trans_le hr
  congr 1
  · field_simp; ring
  · rw [← mul_assoc, mul_div_assoc,← Real.exp_sub]
    congr 2
    ring

theorem tail_scalar_limit {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    {t : ℝ} (ht : 0 < t) (C : ℝ) :
    Tendsto (fun k => (2*C/t^2)*(R k)⁻¹ + 2*C*exp ((-2*t)*R k)) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_atBot.comp (hR.const_mul_atTop_of_neg
    (by linarith : -2*t < 0))
  simpa only [mul_zero,zero_add] using
    (hR.inv_tendsto_atTop.const_mul (2*C/t^2)).add (h.const_mul (2*C))


/-- The exceptional set has vanishing normalized harmonic mass, for
each fixed positive tolerance t. -/
theorem tail_limit_for (J : ℕ → Instance) (P : Finset ℕ) (w : ℝ → ℝ) (a : ℝ)
    (hω : ∀ k i, 0 < weight (J k).F i) (H : Petersson.Inputs)
    (hw : Tendsto (fun k => K (J k)) atTop atTop) {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (h : UniformBoundsFor J P w a t) :
    Tendsto (fun k => let B := box (J k) P a
      (Transfer.tilted (J k).F 1 (hω k)).mass (univ.filter fun i =>
        Real.exp ((3/2+4*t)*Real.log (Real.log (K (J k)))) < |taperedOf B w (eigen (J k).F i)|))
      atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := h
  let R := fun k => log (log (K (J k)))
  have hR : Tendsto R atTop atTop := tendsto_log_atTop.comp (tendsto_log_atTop.comp hw)
  have hg := Transfer.fixed_gram J H hw 0 0
  have hm : Tendsto (fun k => Transfer.total (J k).F 1) atTop (𝓝 1) := by
    simpa only [Transfer.total,Transfer.raw_one,Transfer.index_zero,mean,mul_one,if_pos rfl] using hg
  apply squeeze_zero' (Eventually.of_forall fun _ => Law.mass_nonneg _ _) _ (tail_scalar_limit hR ht C)
  filter_upwards [hc,hR.eventually (eventually_ge_atTop 1),
    hm.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)] with k hk hr hm'
  obtain ⟨s,d,hd,hs,hf⟩ := hk
  let f := fun i => taperedOf (box (J k) P a) w (eigen (J k).F i)
  let ν := Transfer.tilted (J k).F 1 (hω k)
  apply (exceptional_le ν s f hr ht ht' hd).trans
  rw [← tail_scalar hr ht C]
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact (harmonic_average_le _ _ (hω k) hm'.le (fun _ => sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hs (by norm_num))
  · apply div_le_div_of_nonneg_right _ (Real.exp_pos _).le
    exact (harmonic_average_le _ _ (hω k) hm'.le (fun _ => mul_nonneg
      (sq_nonneg _) (sq_nonneg _))).trans (mul_le_mul_of_nonneg_left hf (by norm_num))

theorem tail_limit (J : ℕ → Instance) (P : Finset ℕ) (j : ℕ) (a : ℝ)
    (hω : ∀ k i, 0 < weight (J k).F i) (H : Petersson.Inputs)
    (hw : Tendsto (fun k => K (J k)) atTop atTop) {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (h : UniformBounds J P j a t) :
    Tendsto (fun k => let B := box (J k) P a
      (Transfer.tilted (J k).F 1 (hω k)).mass (univ.filter fun i =>
        Real.exp ((3/2+4*t)*Real.log (Real.log (K (J k)))) < |tapered B j (eigen (J k).F i)|))
      atTop (𝓝 0) :=
  tail_limit_for J P (taper j) a hω H hw ht ht' h

end QuadraticTwists.Typical
