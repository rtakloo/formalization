import HilbertMixedTraceDiagonal

/-! §§24–25, v1 lines 5405–5414 and 5669–5678.
Relate the principal part of a local argument to the global inverse
different and evaluate the resulting negative trace phase. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain HeightOneSpectrum Oscillation
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
local notation "D" => differentIdeal ℤ (𝓞 F)
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
local notation "d" => localExponent D w
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

theorem mixed_different_le (n : ℕ) :
    D ≤ w.maximalIdeal.asIdeal ^ n ↔ n ≤ d := by
  rw [← Ideal.dvd_iff_le,← Associates.mk_le_mk_iff_dvd,Associates.mk_pow,
    Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr (trace_different_nonzero F))
      (Associates.irreducible_mk.mpr w.maximalIdeal.irreducible)]
  rfl

theorem mixed_part_dual (z : fieldAt w) (hz : ‖z‖ ≤ q^d) :
    mixedPart w z ∈ FractionalIdeal.dual ℤ ℚ (1:J) := by
  let a := mixedPart w z
  have h : ‖z - finiteEmbedding w a‖ ≤ 1 ∧ ∀ v : FinitePlace F, v ≠ w → v a ≤ 1 :=
    (mixed_principal_part w z).choose_spec
  have hq : 1 < q := by exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have ha : w a ≤ q^d := by
    rw [← FinitePlace.norm_embedding_eq]
    change ‖finiteEmbedding w a‖ ≤ q^d
    have hv := (IsUltrametricDist.norm_add_le_max z (-(z - finiteEmbedding w a))).trans
      (max_le hz (by rw [norm_neg]; exact h.1.trans (one_le_pow₀ hq.le)))
    simpa using hv
  rw [← inv_inv (FractionalIdeal.dual ℤ ℚ (1:J)),← coeIdeal_differentIdeal ℤ ℚ F (𝓞 F),
    inv_eq_one_div]
  by_cases h0 : a = 0
  · change a ∈ _
    rw [h0]
    exact Submodule.zero_mem _
  let b := (Units.mk0 a h0)⁻¹
  have eq : (b:F)⁻¹ = a := by simp [b]
  change a ∈ _
  rw [← eq]
  apply inverse_local D (trace_different_nonzero F) b
  intro v
  by_cases he : FinitePlace.mk v = w
  · have hv : v = w.maximalIdeal := by rw [← he,FinitePlace.maximalIdeal_mk]
    subst v
    refine ⟨d,(mixed_different_le w d).mpr le_rfl,?_⟩
    rw [FinitePlace.mk_maximalIdeal,Real.rpow_neg (by positivity),Real.rpow_natCast]
    change (q^d)⁻¹ ≤ w ((↑(Units.mk0 a h0)⁻¹):F)
    rw [Units.val_inv_eq_inv_val,map_inv₀]
    exact one_div_le_one_div_of_le (FinitePlace.pos_iff.mpr h0) ha |>
      fun hh => by simpa only [one_div] using hh
  refine ⟨0,by simp,?_⟩
  have hy := h.2 (FinitePlace.mk v) he
  rw [Nat.cast_zero,neg_zero,Real.rpow_zero]
  rw [← eq,map_inv₀] at hy
  exact (inv_le_one₀ (FinitePlace.pos_iff.mpr b.ne_zero)).mp hy

theorem mixed_trace_trivial (z : fieldAt w) (hz : ‖z‖ ≤ q^d) :
    mixedTraceChar w z = 1 := by
  obtain ⟨n,hn⟩ := (dual_iff (1:Jˣ) (mixedPart w z)).mp
    (mixed_part_dual w z hz) 1 (show (1:F) ∈ (1:J) from (FractionalIdeal.mem_one_iff _).mpr ⟨1,map_one _⟩)
  rw [mul_one] at hn
  rw [mixedTraceChar,← hn,charOne,freq]
  push_cast
  convert Complex.exp_int_mul_two_pi_mul_I (-n) using 2
  push_cast
  ring

end QuadraticTwists.Hilbert.Hecke
