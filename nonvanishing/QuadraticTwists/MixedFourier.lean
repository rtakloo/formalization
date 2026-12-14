import QuadraticTwists.MixedInput
import Mathlib.Analysis.Fourier.ZMod

/-! # Reducing periodic Davenport cancellation to additive characters -/
noncomputable section
namespace QuadraticTwists.Arithmetic.MixedInput
open Finset ZMod MixedCharacter TraceError
open scoped ZMod

def phaseSum {q : ℕ} [NeZero q] (j : ZMod q) (n : ℕ) :=
  ∑ i ∈ range n, (ArithmeticFunction.moebius (i+1) : ℂ) *
    stdAddChar (j * ((i+1:ℕ) : ZMod q))

/-- Davenport, exponent three, restricted to rational frequencies. -/
def AdditiveDavenport : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (j : ZMod q) (n : ℕ),
    ‖phaseSum j n‖ ≤ C * (n:ℝ) / scale n ^ 3

theorem finite_expansion {q : ℕ} [NeZero q] (v : ℕ → ℝ) (hv : ∀ n, v (q+n) = v n) :
    ∃ c : ZMod q → ℂ, ∀ i : ℕ, (v i : ℂ) = ∑ j, c j * stdAddChar (j * (i : ZMod q)) := by
  let f := fun j : ZMod q => (v j.val : ℂ)
  have he (i : ℕ) : v (i % q) = v i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases h : i < q
      · rw [Nat.mod_eq_of_lt h]
      rw [Nat.mod_eq_sub_mod (le_of_not_gt h),
        ih (i-q) (Nat.sub_lt (by have := NeZero.pos q; omega) (NeZero.pos q))]
      exact (hv (i-q)).symm.trans (congrArg v (Nat.add_sub_of_le (le_of_not_gt h)))
  refine ⟨fun j => (q:ℂ)⁻¹ * 𝓕 f j, fun i => ?_⟩
  have h := congrFun (dft.symm_apply_apply f) (i : ZMod q)
  rw [invDFT_apply,smul_eq_mul,mul_sum] at h
  have hi : f i = v i := by simp [f,ZMod.val_natCast,he]
  rw [← hi,← h]
  exact sum_congr rfl fun j _ => by rw [smul_eq_mul]; ring

theorem periodic_davenport (d : AdditiveDavenport) : Davenport := by
  obtain ⟨C,hC,hd⟩ := d
  intro q hq v hv _
  letI : NeZero q := ⟨hq.ne'⟩
  obtain ⟨c,hc⟩ := finite_expansion v hv
  let B := ∑ j, ‖c j‖
  have hb : 0 ≤ B := sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨(B+1)*C,by positivity,fun n => ?_⟩
  let m := fun i : ℕ => (ArithmeticFunction.moebius i : ℝ) * v i
  have he : (prefixSum m n : ℂ) = ∑ j, c j * phaseSum j n := by
    simp only [prefixSum,m,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast,
      hc,phaseSum,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  change |prefixSum m n| ≤ _
  rw [← Real.norm_eq_abs,← Complex.norm_real,he]
  have hp := scale_pos n
  apply (norm_sum_le _ _).trans
  simp only [norm_mul]
  calc
    _ ≤ ∑ j, ‖c j‖ * (C * (n:ℝ) / scale n ^ 3) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hd q j n) (norm_nonneg _)
    _ = B * (C * (n:ℝ) / scale n ^ 3) := by rw [← sum_mul]
    _ ≤ (B+1) * (C * (n:ℝ) / scale n ^ 3) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    _ = _ := by ring

theorem additive_input (R : Pair) (d : AdditiveDavenport) :
    ∃ γ C : ℝ, MixedSeries.Input (signed R) (MixedDiagonal.ψ R) (Lproduct R) C ∧
      MixedSeries.HarmonicBound γ C :=
  input R (periodic_davenport d)

end QuadraticTwists.Arithmetic.MixedInput
