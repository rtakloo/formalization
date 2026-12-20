import QuadraticTwists.RankZetaGrowth
import QuadraticTwists.RankDiagonalShift

/-!
# The diagonal integrand as a Gaussian line integral

The integrand of the diagonal carries the modifier of order `j` of the
differentiated weight and the pole of order `b+1` of the Laurent tower,
so its kernel is the even kernel of order `j+b+1` with the coefficients
of the modifier truncated to their own range.  Writing it that way is
what lets the contour move of `PolyShift` be applied to it.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankDiagonalKernel
open Complex Finset Real MeasureTheory LSeries
open scoped Classical
open Arithmetic.RankDiagonalZeta Arithmetic.RankDiagonalSum
open Arithmetic.RankDiagonalLine Arithmetic.DiagonalMellin MellinBounds Sieve
open Arithmetic.Joint.LogTilt.RankProfile QuadraticTwists.DiffTrace

/-- The coefficients of the modifier, extended by zero past its range and
divided by the power of the scale that the Laurent tower contributes. -/
def truncated (T : ℝ) (j b h : ℕ) : ℂ :=
  if h ≤ j/2 then DiffTrace.numerator T j h / (T:ℂ)^(b+1) else 0

/-- **The kernel of the diagonal integrand.** -/
theorem even_shifted (T : ℝ) (hT : T ≠ 0) (j b : ℕ) {s : ℂ} (hs : s ≠ 0) :
    evenKernel (j+b+1) (truncated T j b) s =
      DiffTrace.modifier T j s / ((T:ℂ)*s)^(b+1) := by
  have hTc : (T:ℂ) ≠ 0 := by exact_mod_cast hT
  have hsub : range (j/2+1) ⊆ range ((j+b+1)/2+1) := by
    apply range_subset.mpr
    omega
  have hzero : ∀ h ∈ range ((j+b+1)/2+1), h ∉ range (j/2+1) →
      truncated T j b h * s^(2*h) = 0 := by
    intro h _ hh
    have hnot : ¬ h ≤ j/2 := fun hle => hh (mem_range.mpr (Nat.lt_succ_of_le hle))
    rw [truncated,if_neg hnot,zero_mul]
  have hsum : ∑ h ∈ range ((j+b+1)/2+1), truncated T j b h * s^(2*h)
      = (∑ h ∈ range (j/2+1), DiffTrace.numerator T j h * s^(2*h)) / (T:ℂ)^(b+1) := by
    rw [← Finset.sum_subset hsub hzero,Finset.sum_div]
    refine sum_congr rfl fun h hh => ?_
    rw [truncated,if_pos (Nat.lt_succ_iff.mp (mem_range.mp hh)),div_mul_eq_mul_div]
  have heven := DiffTrace.even_eq T j hs
  rw [evenKernel] at heven
  have hnum : ∑ h ∈ range (j/2+1), DiffTrace.numerator T j h * s^(2*h)
      = DiffTrace.modifier T j s * s^j := by
    rw [← heven,div_mul_cancel₀ _ (pow_ne_zero _ hs)]
  rw [evenKernel,hsum,hnum,mul_pow]
  field_simp
  ring

/-- The analytic part of the diagonal integrand: the Mellin factor, the
divisor, and the Laurent tower of the stripped zeta function. -/
def dnumerator (J : Instance) (b u : ℕ) (z : ℂ) : ℂ :=
  MellinBounds.factor J 1 z * Complex.exp (-z * ((Real.log (u:ℝ)):ℂ)) *
    (DiffTrace.lift (DiffTrace.stripped J.D.q (T J)) b ((T J:ℂ)*z) *
      (Exceptions.PairEuler.cQ J.D.q.primeFactors * (T J:ℂ)))

/-- **The diagonal integral is a Gaussian line integral**, with the even
kernel of order `j+b+1` and an analytic numerator. -/
theorem line_eq (J : Instance) (hT : 0 < T J) (j b u : ℕ) :
    (∫ t : ℝ, kernelAt J j u t * ((1/(T J:ℂ))^b *
        LSeries (logMul^[b] (unitCoeff J.D.q)) (1 + line 2 t)))
      = gaussianLine (j+b+1) (truncated (T J) j b) 2 (dnumerator J b u) := by
  have hTc : (T J:ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  unfold DiffTrace.gaussianLine
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  have hz : line 2 t ≠ 0 := MellinBounds.line_ne (by norm_num) t
  have hTz : (T J:ℂ)*line 2 t ≠ 0 := mul_ne_zero hTc hz
  have hre : 0 < ((T J:ℂ)*line 2 t).re := by
    rw [show ((T J:ℂ)*line 2 t) = ((T J:ℂ))*line 2 t from rfl,Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,line_re,zero_mul,sub_zero]
    linarith
  have hser := lifted_series hT J.D.q J.D.positive b hre
  rw [show ((T J:ℂ)*line 2 t)/(T J:ℂ) = line 2 t by field_simp] at hser
  rw [even_shifted (T J) hT.ne' j b hz,kernelAt,DiffTrace.twisted,
    SmoothMellin.scaled,SmoothMellin.raw,pow_zero,one_mul,dnumerator]
  have hcQ : Exceptions.PairEuler.cQ J.D.q.primeFactors ≠ 0 := by
    rw [Exceptions.PairEuler.cQ]
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have hpc : ((p:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne : ((p:ℕ):ℂ) ≠ 1 := by
      intro h
      have hp1 : p = 1 := by exact_mod_cast h
      omega
    intro h
    apply hne
    field_simp at h
    linear_combination h
  rw [eq_div_iff (mul_ne_zero hcQ hTc)] at hser
  rw [← hser]
  field_simp
  ring

end QuadraticTwists.Arithmetic.RankDiagonalKernel
