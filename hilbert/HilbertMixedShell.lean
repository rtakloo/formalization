import HilbertMixedShift
import HilbertDiagonalShell

/-! §25, v1 lines 5684–5686. The scalar valuation on the good
identity cell determines the torus shell and the additive ball. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory
open scoped Classical
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)

theorem mixed_shell (z b : K) (r : ℕ) :
    integralMatrix w (mixedMatrix z none b) r ↔
      ∃ j : ℕ, j ≤ r ∧ ‖z‖ = q^((r:ℝ)-2*j) ∧ ‖b‖ ≤ q^(r-j) := by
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
  have hb (j : ℕ) (hj : j ≤ r) :
      q^((j:ℝ)-r) * ‖b‖ ≤ 1 ↔ ‖b‖ ≤ q^(r-j) := by
    rw [← neg_sub,Real.rpow_neg hp.le,← Nat.cast_sub hj,Real.rpow_natCast,
      inv_mul_le_iff₀ (pow_pos hp _),mul_one]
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
    obtain ⟨j,hj⟩ := integral_order w s (by simpa [mixedMatrix_none] using hm 1 1) hn
    rw [hj,ht,← div_eq_mul_inv,div_eq_iff hnz] at hs
    have hz := (mul_left_cancel₀ (Real.rpow_pos_of_pos hp _).ne' hs).symm
    have h1 : ‖s‖ * ‖z‖⁻¹ ≤ 1 := by simpa [mixedMatrix_none,norm_mul] using hm 0 0
    rw [ha s j hj hz] at h1
    have hle : j ≤ r := by
      by_contra! e
      exact (not_lt_of_ge h1) (Real.one_lt_rpow hq (sub_pos.mpr (by exact_mod_cast e)))
    refine ⟨j,hle,hz,(hb j hle).mp ?_⟩
    rw [← ha s j hj hz,mul_assoc,mul_comm ‖z‖⁻¹,← div_eq_mul_inv]
    simpa [mixedMatrix_none,norm_mul,norm_div] using hm 0 1
  rintro ⟨j,hle,hz,hb'⟩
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
  have h2 : ‖s‖ * ‖z‖⁻¹ ≤ 1 := by
    rw [ha s j hs hz]
    exact Real.rpow_le_one_of_one_le_of_nonpos hq.le (sub_nonpos.mpr (by exact_mod_cast hle))
  have h3 := (hb j hle).mpr hb'
  rw [← ha s j hs hz,mul_assoc,mul_comm ‖z‖⁻¹,← div_eq_mul_inv] at h3
  intro a c
  fin_cases a <;> fin_cases c <;> simp [mixedMatrix_none,norm_mul,norm_div,h1,h2,h3]

end QuadraticTwists.Hilbert.Hecke
