import HilbertHarmonicQBound
/-! §22, v1 lines 5094–5095. Reciprocal dilation converts the high-strip
growth of the quotient representative into a classical coefficient bound. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Set Complex
open scoped Classical Topology
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  finitePGLHaar_isHaar
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
local notation "G" => TraceGroup ℚ
local notation "Q" => TraceQuotient ℚ
local notation "q" => leftProjection (MonoidHom.range (diagonalPGL ℚ))
local notation "W" => ((1,realDiagonalPGL ℚ (harmonicAxisMatrix 1 one_pos)) : G)

theorem harmonic_dilation_axis (j : InfinitePlace ℚ) {t : ℝ} (ht : 0 < t) :
    harmonicDilation j (Real.sqrt t) = harmonicAxisPoint t := by
  rw [← harmonic_real_lift_axis _ ht,harmonic_real_lift_single j,harmonicDilation,
    Real.sq_sqrt ht.le,show ((↑(t-1:ℝ):ℂ)*I) = (↑t:ℂ)*I-I by push_cast; ring]

theorem harmonic_axis_reciprocal (j : InfinitePlace ℚ) {t : ℝ} (ht : 0 < t) :
    harmonicAxisPoint t * (1,Pi.mulSingle j (realClass (klRotation (Real.pi/2)))) =
      W * harmonicAxisPoint t⁻¹ := by
  apply Prod.ext
  · rfl
  funext v
  rw [Subsingleton.elim v j]
  simp only [harmonicAxisPoint,Prod.snd_mul,Pi.mul_apply,Pi.mulSingle_eq_same,
    dif_pos (inv_pos.mpr ht),dif_pos ht]
  simpa using (harmonic_axis_real 1 one_pos t ht j).symm

variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure] (n : ℕ)
local notation "V" => harmonicFiniteSmooth ν (fun _ => 2*n+1)
local notation "φ" => harmonicRealization ν (fun _ => 2*n+1)

theorem harmonic_low_strip (v : V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 < z.im → z.im ≤ 1 → |z.re| ≤ 1 →
      ‖φ v (q (harmonicRealLift (z-I)))‖ ≤ C * Real.sqrt z.im⁻¹ := by
  let j := Classical.arbitrary (InfinitePlace ℚ)
  obtain ⟨C,hC,hg⟩ := harmonic_realization_growth ν (fun _ => 2*n+1) v j
    ((isCompact_Icc (a:=(-1:ℝ)) (b:=1)).image (harmonic_real_shift_cont.mul continuous_const :
      Continuous (fun x => harmonicRealShift x * W)))
  refine ⟨C,hC,fun z hp hy hx => ?_⟩
  have hi : 1 ≤ z.im⁻¹ := (one_le_inv₀ hp).mpr hy
  have hu : 1 ≤ Real.sqrt z.im⁻¹ := by simpa using Real.sqrt_le_sqrt hi
  have h := hg _ hu _ ⟨z.re,abs_le.mp hx,rfl⟩
  have he := (harmonic_realization_point ν (fun _ => 2*n+1) v j
    (q (harmonicRealLift (z-I)))).1 (Real.pi/2)
  rw [quotientRight_project,harmonic_strip_lift j hp,harmonic_dilation_axis j hp,
    mul_assoc,harmonic_axis_reciprocal j hp,← mul_assoc] at he
  rw [harmonic_dilation_axis j (inv_pos.mpr hp),he,norm_mul,norm_pow,
    Complex.norm_exp_ofReal_mul_I,one_pow,one_mul] at h
  rw [harmonic_strip_lift j hp,harmonic_dilation_axis j hp]
  exact h

theorem harmonic_low_growth (v : V) :
    ∃ C : ℝ, ∀ i : ℕ, ∀ z : ℂ, z.im = ((i:ℝ)+1)⁻¹ → |z.re| ≤ 1 →
      ‖harmonicUpperAxis n (φ v) z‖ ≤ C * ((i:ℝ)+1)^(n+2) := by
  obtain ⟨C,hC,h⟩ := harmonic_low_strip ν n v
  refine ⟨C,fun i z hy hx => ?_⟩
  let m := (i:ℝ)+1
  have hm : 1 ≤ m := by simp [m]
  have hp : 0 < m := zero_lt_one.trans_le hm
  have hz : 0 < z.im := hy.symm ▸ inv_pos.mpr hp
  have hb := h z hz (by rw [hy]; exact inv_le_one_of_one_le₀ hm) hx
  rw [hy,inv_inv] at hb
  have hs : Real.sqrt m ≤ m := (Real.sqrt_le_iff).mpr ⟨hp.le,by nlinarith⟩
  rw [harmonicUpperAxis,norm_mul,norm_inv,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),show 2*n+1+1 = 2*(n+1) by omega,
    pow_mul,Real.sq_sqrt hz.le,hy,← inv_pow,inv_inv]
  refine (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hs hC))
    (by positivity)).trans_eq ?_
  change m^(n+1) * (C*m) = C*m^(n+2)
  ring

end QuadraticTwists.Hilbert.Hecke
