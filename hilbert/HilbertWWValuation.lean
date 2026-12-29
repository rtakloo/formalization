import Mathlib.NumberTheory.NumberField.FinitePlaces
import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! §25. Recover inverse-ideal support directly from local determinant bounds.
The exponent used at each prime need only give a divisor of the index. -/
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain HeightOneSpectrum WithZeroMulInt
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
local notation "J" => FractionalIdeal (𝓞 F)⁰ F

theorem finite_power (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
    (a : 𝓞 F) (ha : a ∈ v.asIdeal ^ n) :
    FinitePlace.mk v (algebraMap (𝓞 F) F a) ≤ (Ideal.absNorm v.asIdeal:ℝ)^(-(n:ℝ)) := by
  have h := (v.intValuation_le_pow_iff_dvd a n).mpr (Ideal.dvd_span_singleton.mpr ha)
  have hh := (toNNReal_strictMono (one_lt_absNorm_nnreal v)).monotone h
  rw [toNNReal_neg_apply _ WithZero.coe_ne_zero] at hh
  change ‖FinitePlace.embedding v (algebraMap (𝓞 F) F a)‖ ≤ _
  rw [FinitePlace.norm_def',valuation_eq_intValuationDef]
  have hp : 0 ≤ (Ideal.absNorm v.asIdeal:ℝ) := by positivity
  rw [Real.rpow_neg hp,Real.rpow_natCast]
  simpa using (NNReal.coe_le_coe.mpr hh)

theorem inverse_local (I : Ideal (𝓞 F)) (hi : I ≠ ⊥) (b : Fˣ)
    (h : ∀ v : HeightOneSpectrum (𝓞 F), ∃ n : ℕ, I ≤ v.asIdeal ^ n ∧
      (Ideal.absNorm v.asIdeal:ℝ)^(-(n:ℝ)) ≤ FinitePlace.mk v (b:F)) :
    (b:F)⁻¹ ∈ (1:J)/(I:J) := by
  apply (FractionalIdeal.mem_div_iff_of_nonzero (FractionalIdeal.coeIdeal_ne_zero.mpr hi)).mpr
  intro y hy
  obtain ⟨a,ha,rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy
  apply (FractionalIdeal.mem_one_iff _).mpr
  apply mem_integers_of_valuation_le_one F
  intro v
  obtain ⟨n,hn,hb⟩ := h v
  have hx := (finite_power v n a (hn ha)).trans hb
  have hp : 0 < FinitePlace.mk v (b:F) := (FinitePlace.mk v).val.pos b.ne_zero
  have he : FinitePlace.mk v ((b:F)⁻¹ * algebraMap (𝓞 F) F a) ≤ 1 := by
    rw [map_mul,map_inv₀,inv_mul_le_iff₀ hp,mul_one]
    exact hx
  change ‖FinitePlace.embedding v _‖ ≤ 1 at he
  rw [FinitePlace.norm_def',NNReal.coe_le_one,toNNReal_le_one_iff (one_lt_absNorm_nnreal v)] at he
  exact he

end QuadraticTwists.Hilbert.Hecke
