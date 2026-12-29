import HilbertMixedShell

/-! §25, v1 lines 5699–5709. Regular good-place support. The
exponent r−j is real, retaining the cases j > r. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory
open scoped Classical
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)

theorem mixed_regular_shell (z t b : K) (r : ℕ) :
    integralMatrix w (mixedMatrix z (some t) b) r ↔
      ∃ j : ℕ, ‖z‖ = q^((r:ℝ)-2*j) ∧ ‖t‖ ≤ q^((r:ℝ)-j) ∧
        ‖b‖ ≤ q^j ∧ ‖b*t+1‖ ≤ q^((r:ℝ)-j) := by
  have hq : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hp := zero_lt_one.trans hq
  have ht (j : ℕ) : (q^(-(j:ℝ)))^2 = q^(-(r:ℝ)) * q^((r:ℝ)-2*j) := by
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
    push_cast
    ring_nf
  have ha (s : K) (j : ℕ) (hs : ‖s‖ = q^(-(j:ℝ))) (hz : ‖z‖ = q^((r:ℝ)-2*j)) :
      ‖s‖ * ‖z‖⁻¹ = q^((j:ℝ)-r) := by
    rw [hs,hz,← Real.rpow_neg hp.le,← Real.rpow_add hp]
    ring_nf
  have htop (s : K) (j : ℕ) (hs : ‖s‖ = q^(-(j:ℝ))) (hz : ‖z‖ = q^((r:ℝ)-2*j)) (x : K) :
      ‖s‖ * (‖x‖ / ‖z‖) ≤ 1 ↔ ‖x‖ ≤ q^((r:ℝ)-j) := by
    rw [div_eq_mul_inv,mul_comm ‖x‖,← mul_assoc,ha s j hs hz,← neg_sub,
      Real.rpow_neg hp.le,inv_mul_le_iff₀ (Real.rpow_pos_of_pos hp _),mul_one]
  have hbot (s : K) (j : ℕ) (hs : ‖s‖ = q^(-(j:ℝ))) :
      ‖s‖ * ‖b‖ ≤ 1 ↔ ‖b‖ ≤ q^j := by
    rw [hs,Real.rpow_neg hp.le,Real.rpow_natCast,inv_mul_le_iff₀ (pow_pos hp _),mul_one]
  have hneg : ‖-1 + -(b*t)‖ = ‖b*t+1‖ := by rw [← neg_add_rev,norm_neg]
  constructor
  · rintro ⟨s,hs,hm⟩
    rw [mixedMatrix_det,norm_inv] at hs
    have hn : s ≠ 0 := by
      intro e
      rw [e,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at hs
      exact (Real.rpow_pos_of_pos hp _).ne hs
    have hnz : ‖z‖ ≠ 0 := by
      intro e
      rw [e,inv_zero,mul_zero] at hs
      exact (Real.rpow_pos_of_pos hp _).ne hs
    obtain ⟨j,hj⟩ := integral_order w s (by simpa [mixedMatrix_regular] using hm 1 0) hn
    rw [hj,ht,← div_eq_mul_inv,div_eq_iff hnz] at hs
    have hz := (mul_left_cancel₀ (Real.rpow_pos_of_pos hp _).ne' hs).symm
    refine ⟨j,hz,(htop s j hj hz t).mp ?_,(hbot s j hj).mp ?_,
      (htop s j hj hz (b*t+1)).mp ?_⟩
    · simpa [mixedMatrix_regular,norm_mul,norm_div,hneg] using hm 0 0
    · simpa [mixedMatrix_regular,norm_mul] using hm 1 1
    · simpa [mixedMatrix_regular,norm_mul,norm_div,hneg] using hm 0 1
  rintro ⟨j,hz,ht',hb,hc⟩
  obtain ⟨p,hp'⟩ := completion_generator w.maximalIdeal
  let s := (p:K)^j
  have hs : ‖s‖ = q^(-(j:ℝ)) := by
    unfold s
    rw [norm_pow,prime_norm _ _ hp',Real.rpow_neg hp.le,Real.rpow_natCast,inv_pow]
  refine ⟨s,?_,?_⟩
  · rw [mixedMatrix_det,norm_inv,hs,ht,hz,mul_inv_cancel_right₀ (Real.rpow_pos_of_pos hp _).ne']
  have h1 : ‖s‖ ≤ 1 := by
    rw [hs]
    exact Real.rpow_le_one_of_one_le_of_nonpos hq.le (by simp)
  have h2 := (htop s j hs hz t).mpr ht'
  have h3 := (htop s j hs hz (b*t+1)).mpr hc
  have h4 := (hbot s j hs).mpr hb
  intro a c
  fin_cases a <;> fin_cases c <;> simp [mixedMatrix_regular,norm_mul,norm_div,hneg,h1,h2,h3,h4]

end QuadraticTwists.Hilbert.Hecke
