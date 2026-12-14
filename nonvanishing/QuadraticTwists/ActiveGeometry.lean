import QuadraticTwists.CandidateTrace

/-! # Ratio and determinant bounds at the active saddle -/
noncomputable section
namespace QuadraticTwists.SaddleGeometry
open Real Arithmetic Arithmetic.Sieve SaddleSum Finset

theorem log_eight : log 8 ≤ 4 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow]
  norm_num
  linarith

theorem center_bound {J : Instance} {Q v : ℕ} {t : Triple} {b : Grid} {ξ : ℝ}
    (ht : Candidate (Q^2*v) t) (hb : b ∈ CandidateSum.boxes J Q v ξ t) :
    |center Q t b| ≤ 2 := by
  have hz := (mem_filter.mp hb).2.2
  rw [Frequency.kept,Nat.sub_add_cancel ht.1] at hz
  obtain ⟨_,_,ha,hb'⟩ := Frequency.survivor hz
  rw [freq_eq,freq_eq] at ha hb'
  have hp := freq_pos ht b
  have hp₁ := abs_pos.mpr (left_ne_zero_of_mul hp.ne')
  have hp₂ := abs_pos.mpr (right_ne_zero_of_mul hp.ne')
  have hu : |B' Q t b| / |A Q t b| < 8 := (div_lt_iff₀ hp₁).mpr hb'
  have hv : |A Q t b| / |B' Q t b| < 8 := (div_lt_iff₀ hp₂).mpr ha
  have h₁ := (Real.log_le_log (div_pos hp₂ hp₁) hu.le).trans log_eight
  have h₂ := (Real.log_le_log (div_pos hp₁ hp₂) hv.le).trans log_eight
  rw [Real.log_div hp₂.ne' hp₁.ne'] at h₁
  rw [Real.log_div hp₁.ne' hp₂.ne'] at h₂
  rw [center,Saddle.z0,← Real.log_abs,abs_div (B' Q t b) (A Q t b),Real.log_div hp₂.ne' hp₁.ne']
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem delta_le {Q v : ℕ} {t : Triple} (ht : Candidate (Q^2*v) t) (b : Grid) :
    Δ Q v t b ≤ C v t b ∧ U Q t b ≤ C v t b := by
  obtain ⟨hc,ha,he⟩ := discriminant ht b
  have hh : U Q t b ^ 2 = A Q t b * B' Q t b := Real.sq_sqrt ha
  constructor
  · exact le_of_sq_le_sq (by linarith) hc.le
  · exact le_of_sq_le_sq (by linarith [sq_nonneg (Δ Q v t b)]) hc.le

end QuadraticTwists.SaddleGeometry
