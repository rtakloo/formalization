import HilbertMixedTraceConductor
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! §§24–25, v1 lines 5405–5414, 5669–5678. Triviality one step
beyond the inverse different would make the trace integral on a
strictly larger inverse prime power, contradicting the different. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain HeightOneSpectrum Oscillation
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
local notation "D" => differentIdeal ℤ (𝓞 F)
local notation "P" => w.maximalIdeal.asIdeal
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
local notation "d" => localExponent D w
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

theorem mixed_inverse_prime_bounds (n : ℕ) (x : F) (hx : x ∈ ((P^n : Ideal (𝓞 F)) : J)⁻¹) :
    ‖finiteEmbedding w x‖ ≤ q^n ∧ ∀ v : FinitePlace F, v ≠ w → v x ≤ 1 := by
  rw [inv_eq_one_div] at hx
  have h := (FractionalIdeal.mem_div_iff_of_nonzero
    (FractionalIdeal.coeIdeal_ne_zero.mpr (pow_ne_zero n w.maximalIdeal.ne_bot))).mp hx
  have bound (a : 𝓞 F) (ha : a ∈ P) (v : FinitePlace F) : v x * v (a:F)^n ≤ 1 := by
    have hm : (algebraMap (𝓞 F) F (a^n)) ∈ ((P^n : Ideal (𝓞 F)) : J) :=
      (FractionalIdeal.mem_coeIdeal _).mpr ⟨a^n,Ideal.pow_mem_pow ha n,rfl⟩
    obtain ⟨b,hb⟩ := (FractionalIdeal.mem_one_iff _).mp (h _ hm)
    rw [← map_pow,← map_mul,← map_pow (algebraMap (𝓞 F) F) a n,← hb,← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one _ _
  constructor
  · obtain ⟨a,ha⟩ := w.maximalIdeal.intValuation_exists_uniformizer
    have hn : w (a:F) = q⁻¹ := by
      rw [← FinitePlace.norm_embedding_eq,FinitePlace.norm_def_int,ha]
      simp [WithZeroMulInt.toNNReal_neg_apply]
    have hq : 1 < q := by exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
    have ham : a ∈ P := by
      rw [← FinitePlace.norm_lt_one_iff_mem,FinitePlace.norm_embedding_eq,hn]
      exact inv_lt_one_of_one_lt₀ hq
    have he := bound a ham w
    rw [hn,inv_pow,← div_eq_mul_inv,div_le_iff₀ (pow_pos (zero_lt_one.trans hq) n),one_mul] at he
    exact (FinitePlace.norm_embedding_eq w x).le.trans he
  intro v hv
  have hn : P ≠ v.maximalIdeal.asIdeal := fun e =>
    hv (FinitePlace.maximalIdeal_injective (HeightOneSpectrum.ext e.symm))
  obtain ⟨a,ha,b,hb,hab⟩ := (Ideal.isCoprime_of_isMaximal hn).exists
  have he : v (a:F) = 1 := by
    rw [← FinitePlace.norm_embedding_eq,FinitePlace.norm_eq_one_iff_not_mem]
    intro hm
    exact v.maximalIdeal.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (hab ▸ add_mem hm hb))
  simpa only [he,one_pow,mul_one] using bound a ha v

theorem mixed_trace_witness :
    ∃ y : fieldAt w, ‖y‖ ≤ q^(d+1) ∧ mixedTraceChar w y ≠ 1 := by
  by_contra! h
  have hle : D ≤ P^(d+1) := by
    rw [differentialIdeal_le_iff (K:=ℚ) (L:=F) (pow_ne_zero _ w.maximalIdeal.ne_bot)]
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨hn,ho⟩ := mixed_inverse_prime_bounds w (d+1) x hx
    have he := h _ hn
    rw [mixed_trace_part_eval w _ x (by simp) ho,charOne,freq,Complex.exp_eq_one_iff] at he
    obtain ⟨m,hm⟩ := he
    have hc : (-((Algebra.trace ℚ F x : ℝ) : ℂ)) = (m:ℂ) := by
      apply mul_right_cancel₀ (show (2 * (Real.pi:ℂ) * Complex.I) ≠ 0 by
        exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
      rw [← hm,Complex.ofReal_neg]
      ring
    rw [Submodule.one_eq_range]
    refine ⟨-m,?_⟩
    change algebraMap ℤ ℚ (-m) = Algebra.trace ℚ F x
    rw [map_neg]
    change -(m:ℚ) = Algebra.trace ℚ F x
    apply Complex.ofReal_injective.comp (Rat.cast_injective : Function.Injective (fun y : ℚ => (y:ℝ)))
    simp only [Function.comp_apply,Rat.cast_neg,Rat.cast_intCast,Complex.ofReal_neg,Complex.ofReal_intCast]
    rw [← hc,neg_neg]
  exact (Nat.not_succ_le_self d) ((mixed_different_le w _).mp hle)

theorem mixed_trace_exact : BallConductor (F:=F) w (mixedTraceChar w) d :=
  ⟨mixed_trace_char_add w,mixed_trace_trivial w,mixed_trace_witness w⟩

end QuadraticTwists.Hilbert.Hecke
