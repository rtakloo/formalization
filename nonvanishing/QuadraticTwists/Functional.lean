import QuadraticTwists.TraceError
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Deriving the symmetric approximate functional equation (§5)
On the left line the analytic continuation of the completion is essential.
Pointwise totalized Gamma can give the wrong value at a pole.
-/
noncomputable section
open MeasureTheory Real Finset Filter
namespace QuadraticTwists.Arithmetic.Functional
open Sieve TraceError

def s (t : ℝ) := (2:ℂ) + t*Complex.I
def g (z : ℂ) := Complex.exp (z^2) / (2*Real.pi*z)
def vertical (F : ℂ → ℂ) := ∫ t : ℝ, g (s t) * F (s t)
def strip (F : ℂ → ℂ) := ∃ B : ℝ, ∀ z : ℂ, |z.re| ≤ 2 → ‖F z‖ ≤ B

/-- Standard contour shift through the only pole of exp(z²) F(z) / z.
The left line uses t replaced by -t. -/
def ResidueShift : Prop :=
  ∀ F : ℂ → ℂ, AnalyticOnNhd ℂ F Set.univ → strip F →
  vertical F - (∫ t : ℝ, g (-s t) * F (-s t)) = F 0

/-- Positive-sign specialization of Lau §1 (1.2)–(1.3). -/
structure Completion (J : Instance) (i : Fin J.F.d) where
  F : ℂ → ℂ
  entire : AnalyticOnNhd ℂ F Set.univ
  bounded : strip F
  right : ∀ z : ℂ, 0 ≤ z.re → F z = J.completed i z
  even : ∀ z, F (-z) = F z

variable (J : Instance)
def factorAt (z : ℂ) :=
  ((J.D.q : ℂ) / (2 * Real.pi)) ^ z *
    Complex.Gamma ((J.F.halfWeight : ℂ) + z) / Complex.Gamma J.F.halfWeight
def kernel (t : ℝ) := g (s t) * factorAt J (s t)
def weightAt (n : ℕ) := ∫ t : ℝ, kernel J t / (n : ℂ) ^ s t

theorem s_re (t : ℝ) : (s t).re = 2 := by simp [s]
theorem reflect (t : ℝ) : g (-s t) = -g (s t) := by simp [g,neg_sq,div_neg]

theorem double (i : Fin J.F.d) (h : Completion J i) (hr : ResidueShift) :
    2 * vertical h.F = J.X.central i := by
  have e := hr h.F h.entire h.bounded
  simp_rw [reflect,h.even,neg_mul,integral_neg,h.right 0 (by simp),Instance.completed_zero] at e
  rw [two_mul]
  simpa only [sub_neg_eq_add,vertical] using e

def termAt (i : Fin J.F.d) (n : ℕ) (t : ℝ) :=
  kernel J t * LSeries.term (coefficients J.F J.D i) (J.F.halfWeight + s t) n

theorem terms (i : Fin J.F.d) (h : Completion J i) (t : ℝ) :
    HasSum (fun n => termAt J i n t) (g (s t) * h.F (s t)) := by
  rw [h.right (s t) (by rw [s_re]; norm_num)]
  have hs := J.X.series i (J.F.halfWeight + s t) (by
    rw [Complex.add_re,Complex.natCast_re,s_re]; linarith)
  unfold LSeriesHasSum at hs
  simpa only [kernel,termAt,factorAt,Instance.completed,mul_assoc] using hs.mul_left (kernel J t)


def major (i : Fin J.F.d) :=
  LSeries.term (coefficients J.F J.D i) (J.F.halfWeight + s 0)

theorem term_norm (i : Fin J.F.d) (n : ℕ) (t : ℝ) :
    ‖termAt J i n t‖ = ‖kernel J t‖ * ‖major J i n‖ := by
  simp only [termAt,major,norm_mul,LSeries.norm_term_eq,Complex.add_re,s_re]

theorem integrate (i : Fin J.F.d) (h : Completion J i)
    (hk : Integrable (kernel J)) :
    HasSum (fun n => ∫ t : ℝ, termAt J i n t) (vertical h.F) := by
  have hi (n : ℕ) : Integrable (termAt J i n) := by
    have hc : Continuous (fun t => LSeries.term (coefficients J.F J.D i)
        (J.F.halfWeight + s t) n) := by
      by_cases hn : n = 0
      · simp [hn,continuous_const]
      · simp_rw [LSeries.term_of_ne_zero hn,Complex.cpow_def_of_ne_zero
          (Nat.cast_ne_zero.mpr hn : (n:ℂ) ≠ 0),s]
        apply Continuous.div
        · exact continuous_const
        · fun_prop
        · exact fun _ => Complex.exp_ne_zero _
    exact (hk.norm.mul_const ‖major J i n‖).mono'
      (hk.aestronglyMeasurable.mul hc.aestronglyMeasurable)
      (Eventually.of_forall fun t => (term_norm J i n t).le)
  have hu : Summable (major J i) :=
    (J.X.series i _ (by rw [Complex.add_re,Complex.natCast_re,s_re]; linarith)).summable
  have hs : Summable (fun n => ∫ t : ℝ, ‖termAt J i n t‖) := by
    simp_rw [term_norm,integral_mul_const]
    exact hu.norm.mul_left _
  have H := hasSum_integral_of_summable_integral_norm hi hs
  simp_rw [(terms J i h _).tsum_eq] at H
  exact H

theorem integrated (i : Fin J.F.d) (n : ℕ) :
    (∫ t : ℝ, termAt J i n t) =
    weightAt J n * LSeries.term (coefficients J.F J.D i) J.F.halfWeight n := by
  by_cases hn : n = 0
  · simp [hn,termAt]
  rw [weightAt,← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  rw [termAt,LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn,
    Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn)]
  ring

theorem unnormalize (n l : ℕ) (hn : 0 < n) :
    √(n:ℝ) * (n:ℝ)^(((2:ℝ)*l-1)/2) = (n:ℝ)^l := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_add (by positivity),
    show (1:ℝ)/2 + (2*l-1)/2 = l by ring,Real.rpow_natCast]

def RealCoefficients : Prop :=
  ∀ i n, ((coefficients J.F J.D i n) : ℂ) =
    ((J.D.value n).re : ℂ) * ((Arithmetic.coeff (J.F.forms i) n).re : ℂ)

theorem normalize (i : Fin J.F.d) (h : RealCoefficients J) (n : ℕ) :
    LSeries.term (coefficients J.F J.D i) J.F.halfWeight n =
    ((alpha J.D n * eigen J.F i n : ℝ) : ℂ) := by
  by_cases hn : n = 0
  · simp [hn,alpha]
  unfold alpha eigen
  rw [div_mul_div_comm,unnormalize n _ (Nat.pos_of_ne_zero hn),
    LSeries.term_of_ne_zero hn,Complex.cpow_natCast,h]
  push_cast
  rfl

def V (n : ℕ) := (weightAt J n).re

/-- Equation (5.1) in the paper, with the Mellin weight fixed by its
integral. The term at 0 vanishes by the L-series convention. -/
theorem symmetric (i : Fin J.F.d) (h : Completion J i)
    (hr : ResidueShift) (hk : Integrable (kernel J)) (hc : RealCoefficients J) :
    HasSum (fun n => coeffV J (V J) n * eigen J.F i n) (central J i) := by
  have H := (integrate J i h hk).mul_left 2
  rw [double J i h hr] at H
  apply (Complex.reCLM.hasSum H).congr_fun
  intro n
  rw [integrated,normalize J i hc]
  simp [coeffV,V]
  ring

end QuadraticTwists.Arithmetic.Functional
