import QuadraticTwists.ProductReindex
import QuadraticTwists.ProductAggregate
import QuadraticTwists.ProductScales

/-! # The mixed trace with separate Fourier periods and its diagonal (§20.1) -/
noncomputable section
namespace QuadraticTwists.Arithmetic.MixedTrace
open Finset Real DoublePoisson Poisson Sieve TraceError

variable {ι : Type} (P : Pair) (T : Partition ι)

def separate (u v : ℕ) :=
  ∑' k : ℕ, ∑' b, ∑' z, ProductPeriod.wave (Gauss.data P.D₁) (Gauss.data P.D₂) v (k+1)
    (cut T (Kernel.F (left P) (Joint.second P) u v (k+1)) b) z

theorem separate_eq (A : Formula) (hlt : P.D₂.q < P.D₁.q)
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) : separate P T u v = waves P T u v := by
  refine tsum_congr fun k => tsum_congr fun b => ?_
  have h := packet_sum (c := k+1) T (left P) (Joint.second P) A (firstPeriod P)
    (secondPeriod P) hu hv b
  rw [mixed_zero additive _ _ _ hlt,zero_mul,sub_zero] at h
  exact (ProductPeriod.wave_sum (c := k+1) (firstPeriod P) (secondPeriod P)
    T (left P) (Joint.second P) A hu hv b hlt).tsum_eq.trans h.tsum_eq.symm

def separate_off (r : ℕ) :=
  ∑ u ∈ r.divisors, 4 * (alpha P.D₁ u : ℂ) * OffSeries.outer (left P) * separate P T u (r/u)

theorem separate_split [Countable ι] (A : Formula) (H : FirstMoment.External)
    (hh : SecondStart.Hecke) (hk : 6 ≤ K (left P))
    (hlt : P.D₂.q < P.D₁.q) (r : ℕ) (hr : 0 < r) :
    (mixedError P r : ℂ) = separate_off P T r + (error P r : ℂ) := by
  rw [exact_split P T A H hh hk hlt r hr]
  refine congrArg (fun a : ℂ => a + (error P r : ℂ)) ?_
  unfold oscillation separate_off part
  refine sum_congr rfl fun u hu => ?_
  rw [separate_eq P T A hlt (indices hu).1 (indices hu).2]

/-- The finite sum over divisors costs at most τ(r) times the uniform
bound at r. Here B includes the square root of q₁q₂. -/
theorem separate_bound {r : ℕ} {B : ℝ} (hb : 0 ≤ B)
    (hs : ∀ u ∈ r.divisors, ‖separate P T u (r/u)‖ ≤ B * √((r/u:ℕ):ℝ)) :
    ‖separate_off P T r‖ ≤ tau r * (8*π*B*√(r:ℝ)) := by
  have ho : ‖OffSeries.outer (left P)‖ = 2*π := by
    simp [OffSeries.outer,norm_mul,norm_pow,abs_of_pos Real.pi_pos]
  refine (norm_sum_le _ _).trans ?_
  have h (u : ℕ) (hu : u ∈ r.divisors) :
      ‖4 * (alpha P.D₁ u : ℂ) * OffSeries.outer (left P) * separate P T u (r/u)‖ ≤
        8*π*B*√(r:ℝ) := by
    have ha := FirstMoment.character P.D₁ u
    have hi := (hs u hu).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt
      (Nat.cast_le.mpr (Nat.div_le_self r u))) hb)
    rw [norm_mul,norm_mul,norm_mul,ho,Complex.norm_real,Real.norm_eq_abs,
      show ‖(4:ℂ)‖ = 4 by norm_num]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 4))
      (by positivity : 0 ≤ 2*π)) hi (norm_nonneg _) (by positivity)).trans_eq (by ring)
  refine (sum_le_sum h).trans_eq ?_
  have hcount : (r.divisors.card:ℝ) = tau r := by
    simpa only [sum_const,nsmul_eq_mul,mul_one,tau] using
      (Nat.sum_divisorsAntidiagonal (n:=r) (fun _ _ => (1:ℝ))).symm
  rw [sum_const,nsmul_eq_mul,hcount]

end QuadraticTwists.Arithmetic.MixedTrace
