import QuadraticTwists.RankComplement
import QuadraticTwists.RankKernel

/-!
# The zero frequency of the differentiated dual sum

The inner integral of the zero frequency `RankKernel.I₀` is the
complementary Bessel integral of §21.1, so the whole zero frequency is
the integral of the kernel `RankKernel.G` whose coprime sum the diagonal
carries.  This is the cancellation announced in `RankMixedSplit`: the
term that the passage from the residue polynomial back to the second
weight introduced on the diagonal is exactly the zero frequency of the
dual sum.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankZeroFrequency

open Real MeasureTheory Set
open Petersson (bessel order)
open Arithmetic.Joint.LogTilt.RankProfile

/-- **The zero frequency is the integral of the dual kernel.** -/
theorem zero_integral (hgs : DiffTrace.GaussianShift) (H : Arithmetic.Complement.DLMF)
    (J : Instance) (hT : 1 ≤ T J) (hK : 4 < Sieve.K J) (j l : ℕ) {u v : ℝ}
    (hv : 0 < v) :
    RankKernel.I₀ J j l u v
      = (-1:ℝ)^l * (J.D.q/(2*π*√v)) * ∫ x in Ioi (0:ℝ), RankKernel.G J j l u v x := by
  have hq : (0:ℝ) < J.D.q := by exact_mod_cast J.D.positive
  simp only [RankKernel.I₀,RankKernel.G,RankKernel.V]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : (0:ℝ) < x := hx
  have hvx : (0:ℝ) < v*x := mul_pos hv hx'
  have hinner : (∫ y in Ioi (0:ℝ), DiffTrace.weighted J (T J) j 2 (u*x) *
      DiffTrace.weighted J (T J) l 2 y / √(x*y) *
      bessel (order J) (4*π*√(v*x*y)/J.D.q))
      = (DiffTrace.weighted J (T J) j 2 (u*x) / √x) * ((-1:ℝ)^l * (J.D.q / (2*π*√(v*x))) *
        (DiffTrace.B J (T J) l (v*x) - DiffTrace.weighted J (T J) l 2 (v*x))) := by
    rw [← Arithmetic.RankComplement.bessel_complement J l hgs hT hvx hK H,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy' : (0:ℝ) < y := hy
    have hsy : (0:ℝ) < √y := Real.sqrt_pos.mpr hy'
    have hsx : (0:ℝ) < √x := Real.sqrt_pos.mpr hx'
    rw [Real.sqrt_mul hx'.le]
    field_simp
    ring
  rw [hinner,Real.sqrt_mul hv.le]
  have hs : √x * √x = x := Real.mul_self_sqrt hx'.le
  have hsx : (0:ℝ) < √x := Real.sqrt_pos.mpr hx'
  have hsv : (0:ℝ) < √v := Real.sqrt_pos.mpr hv
  field_simp
  ring_nf
  rw [Real.sq_sqrt hx'.le]
  ring

open Poisson

/-- **One divisor pair of the zero frequency**, with the arithmetic
coefficient supplied by the complete sum at the modulus of the twist.
The sign of the second pole factor is carried on the integral. -/
theorem contribution (hgs : DiffTrace.GaussianShift) (H : Arithmetic.Complement.DLMF)
    (J : Instance) (hT : 1 ≤ T J) (j l : ℕ) (D : Primitive) [NeZero D.q] (hq : D.q = J.D.q)
    (hsgn : (-1:ℂ)^J.F.halfWeight * D.χ (-1) = (-1:ℂ)^j)
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (h : 4 < Sieve.K J) :
    4*D.χ u / (√(u:ℝ):ℂ) * (2*(π:ℂ)*(-1:ℂ)^J.F.halfWeight) *
        P D.q (individual D) (individual D) v 0 0 * (RankKernel.I₀ J j l u v:ℂ) =
    4*D.χ ((u:ℤ)*v) / (√((u:ℝ)*v):ℂ) * (TraceError.cq J.D:ℂ) *
      (((-1:ℝ)^(j+l) * ∫ x in Ioi (0:ℝ), RankKernel.G J j l u v x :ℝ):ℂ) := by
  rw [square_zero additive,
    zero_integral hgs H J hT h j l (by exact_mod_cast hv : 0 < (v:ℝ))]
  rw [map_mul,Real.sqrt_mul (Nat.cast_nonneg _)]
  unfold TraceError.cq
  rw [hq]
  push_cast
  have hn : (J.D.q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr J.D.positive.ne'
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hu' : (√(u:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hv' : (√(v:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp
  linear_combination (D.χ (u:ℤ) * (π:ℂ) * (J.D.q.totient:ℂ) * D.χ (v:ℤ) * (J.D.q:ℂ)^2 *
    ((∫ x in Ioi (0:ℝ), RankKernel.G J j l (u:ℝ) (v:ℝ) x : ℝ):ℂ) * (√(u:ℝ):ℂ) * (√(v:ℝ):ℂ) *
    (-1:ℂ)^l * 8) * hsgn

/-- **The zero frequency over the divisor pairs of the trace index.** -/
theorem zero_frequency (hgs : DiffTrace.GaussianShift) (H : Arithmetic.Complement.DLMF)
    (J : Instance) (hT : 1 ≤ T J) (j l : ℕ) (D : Primitive) [NeZero D.q] (hq : D.q = J.D.q)
    (hsgn : (-1:ℂ)^J.F.halfWeight * D.χ (-1) = (-1:ℂ)^j) (r : ℕ) (h : 4 < Sieve.K J) :
    (∑ d ∈ r.divisorsAntidiagonal,
      4*D.χ d.1 / (√(d.1:ℝ):ℂ) * (2*(π:ℂ)*(-1:ℂ)^J.F.halfWeight) *
        P D.q (individual D) (individual D) d.2 0 0 * (RankKernel.I₀ J j l d.1 d.2:ℂ)) =
      4*D.χ r / (√(r:ℝ):ℂ) * (TraceError.cq J.D:ℂ) *
        ∑ d ∈ r.divisorsAntidiagonal,
          (((-1:ℝ)^(j+l) * ∫ x in Ioi (0:ℝ), RankKernel.G J j l d.1 d.2 x :ℝ):ℂ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hu := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hd)
  have hv := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hd)
  rw [contribution hgs H J hT j l D hq hsgn hu hv h,← Nat.cast_mul,← Nat.cast_mul,
    (Nat.mem_divisorsAntidiagonal.mp hd).1]

end QuadraticTwists.Arithmetic.RankZeroFrequency
