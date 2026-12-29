import HilbertMixedAxisDomains
import HilbertPairing
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Coprime.Lemmas

/-! §§24–25, v1 lines 5405–5414, 5669–5678. Define the finite phase by
the negative trace of a principal part integral away from one place.
For the later diagonal product calculation one must subtract all
principal parts, leaving an algebraic integer. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain HeightOneSpectrum WithZeroMulInt Finset Oscillation
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "U" => AdeleRing (𝓞 F) F
local notation "ι" => algebraMap F U
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

theorem mixed_clear_power (v : P) (x : F) :
    ∃ n : ℕ, ∀ a ∈ v.maximalIdeal.asIdeal ^ n, v ((a:F)*x) ≤ 1 := by
  have hq : 1 < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast one_lt_absNorm v.maximalIdeal
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (v x) hq
  refine ⟨n,fun a ha => ?_⟩
  have h := finite_power v.maximalIdeal n a ha
  rw [FinitePlace.mk_maximalIdeal,Real.rpow_neg (by positivity),Real.rpow_natCast] at h
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_right h (v.val.nonneg _)).trans
    ((inv_mul_le_iff₀ (pow_pos (zero_lt_one.trans hq) n)).mpr (by simpa using hn.le))

theorem mixed_principal_part (w : P) (z : fieldAt w) :
    ∃ y : F, ‖z - finiteEmbedding w y‖ ≤ 1 ∧ ∀ v : P, v ≠ w → v y ≤ 1 := by
  have hd : DenseRange (finiteEmbedding w) := by
    change DenseRange (FinitePlace.embedding w.maximalIdeal)
    exact UniformSpace.Completion.denseRange_coe
  obtain ⟨x,hx⟩ := Metric.denseRange_iff.mp hd z 1 zero_lt_one
  rw [dist_eq_norm] at hx
  have hx1 := (completion_le w.maximalIdeal _).mp hx.le
  choose n hn using fun v : P => mixed_clear_power v x
  let T := (integral_cofinite (ι x,ι x)).toFinset.erase w
  let I := fun v : P => v.maximalIdeal.asIdeal ^ n v
  have hc : IsCoprime (I w) (∏ v ∈ T, I v) := by
    apply IsCoprime.prod_right
    intro v hv
    have he : w.maximalIdeal.asIdeal ≠ v.maximalIdeal.asIdeal :=
      fun e => (mem_erase.mp hv).1 (FinitePlace.maximalIdeal_injective (HeightOneSpectrum.ext e.symm))
    exact (Ideal.isCoprime_of_isMaximal he).pow
  obtain ⟨a,ha,b,hb,hab⟩ := hc.exists
  refine ⟨(b:F)*x,?_,?_⟩
  · have he : x-(b:F)*x = (a:F)*x := by
      rw [← one_sub_mul,← show ((a:F)+(b:F)) = 1 by exact_mod_cast hab,add_sub_cancel_right]
    have h := hn w a ha
    rw [← he,← FinitePlace.norm_embedding_eq,map_sub,completion_le] at h
    rw [completion_le,← sub_add_sub_cancel z (finiteEmbedding w x)]
    exact (Valued.v.map_add _ _).trans (max_le hx1 h)
  intro v hv
  by_cases ht : v ∈ T
  · exact hn v b ((Ideal.dvd_iff_le.mp (dvd_prod_of_mem I ht)) hb)
  have hvx : (ι x).2 v.maximalIdeal ∈ v.maximalIdeal.adicCompletionIntegers F := by
    by_contra hh
    exact ht (mem_erase.mpr ⟨hv, (integral_cofinite (ι x,ι x)).mem_toFinset.mpr (fun h => hh h.1)⟩)
  rw [map_mul]
  exact mul_le_one₀ (by rw [← FinitePlace.norm_embedding_eq]; exact FinitePlace.norm_le_one _ _)
    (v.val.nonneg _) (by rw [← FinitePlace.norm_embedding_eq]; exact (completion_le _ _).mpr hvx)

def mixedPart (w : P) (z : fieldAt w) : F := (mixed_principal_part w z).choose

def mixedTraceChar (w : P) (z : fieldAt w) : ℂ :=
  charOne (-(Algebra.trace ℚ F (mixedPart w z) : ℝ))

theorem mixed_trace_integral (x : F) (h : ∀ v : P, v x ≤ 1) :
    charOne (Algebra.trace ℚ F x : ℝ) = 1 := by
  obtain ⟨a,rfl⟩ := mem_integers_of_valuation_le_one F x (R := 𝓞 F) (by
    intro v
    have hi := h (FinitePlace.mk v)
    rw [FinitePlace.mk_apply,FinitePlace.norm_def',NNReal.coe_le_one,
      toNNReal_le_one_iff (one_lt_absNorm_nnreal v)] at hi
    exact hi)
  change charOne (Algebra.trace ℚ F (a:F) : ℝ) = 1
  rw [← Algebra.coe_trace_int,charOne,freq]
  push_cast
  convert Complex.exp_int_mul_two_pi_mul_I (Algebra.trace ℤ (𝓞 F) a) using 2
  ring

end QuadraticTwists.Hilbert.Hecke
