import QuadraticTwists.Linear
import QuadraticTwists.SharpDiagonal
import QuadraticTwists.SharpRegroup

/-! # The exact harmonic second moment with no local tests in §10 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open Finset Real Squarefree TraceError HarmonicBox

theorem empty_test_factor (J : Instance) : factor J ∅ = cq J.D := by
  have h := congrArg (fun r : ℚ => (r:ℝ)) (Nat.totient_eq_mul_prod_factors J.D.q)
  push_cast at h
  rw [factor,forbidden_eq,empty_union,cq,h,mul_div_cancel_left₀ _
    (Nat.cast_ne_zero.mpr J.D.positive.ne')]
  simp only [one_div]

/-- Hecke expansion of the trace against two integer indices.
The sum ranges over the actual common divisors. -/
theorem sharp_hecke_entry (J : Instance) (H : SecondStart.Hecke)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    mean J.F (fun i => eigen J.F i m * eigen J.F i n * (central J i)^2) =
      (∑ b ∈ (m.gcd n).divisors, squareMain J (m/b*(n/b))) +
      ∑ b ∈ (m.gcd n).divisors, squareError J (m/b*(n/b)) := by
  have hd : (m.divisors.filter (fun b => b ∣ n)) = (m.gcd n).divisors := by
    ext b
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff,hm.ne',
      (Nat.gcd_pos_of_pos_left n hm).ne',ne_eq,not_false_eq_true,and_true]
  have he (i : Fin J.F.d) : eigen J.F i m * eigen J.F i n =
      ∑ b ∈ (m.gcd n).divisors, eigen J.F i (m/b*(n/b)) := by
    rw [H _ i m n hm hn,← sum_filter,hd]
  rw [← sum_add_distrib]
  simp only [squareError,add_sub_cancel,mean,he,sum_mul,mul_sum]
  exact sum_comm

/-- The arithmetic moment of two atoms contains the two character factors
exactly once, including when their indices share prime divisors. -/
theorem sharp_atom_pair (B : Box) (hp : B.P = ∅) (H : SecondStart.Hecke)
    (m n : Divisor B.Place) :
    mean B.J.F (fun i => B.atom m i * B.atom n i) =
      alpha B.J.D (ix B m) * alpha B.J.D (ix B n) *
        (∑ b ∈ (Nat.gcd (ix B m) (ix B n)).divisors,
          squareMain B.J (ix B m/b*(ix B n/b))) +
      alpha B.J.D (ix B m) * alpha B.J.D (ix B n) *
        (∑ b ∈ (Nat.gcd (ix B m) (ix B n)).divisors,
          squareError B.J (ix B m/b*(ix B n/b))) := by
  rw [← mul_add, ← sharp_hecke_entry B.J H (ix_pos B m) (ix_pos B n)]
  have htest (i : Fin B.J.F.d) : test B.J B.P i = 1 := by simp [test,hp]
  rw [mean,mean,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Box.atom,Box.atom,htest,monomial_eq B m H i,monomial_eq B n H i,central]
  ring

/-- Bilinear expansion with the unnormalized Petersson weights. -/
theorem sharp_second_expand (B : Box) :
    mean B.J.F (fun i => B.value i ^ 2) =
      (∑ m, ∑ n, sharp B.p B.X m * sharp B.p B.X n *
        mean B.J.F (fun i => B.atom m i * B.atom n i)) / (4 * B.normalizer ^ 2) := by
  unfold mean
  simp_rw [B.raw,div_pow,← mul_div_assoc]
  rw [← Finset.sum_div, mul_pow,show (2:ℝ)^2 = 4 by norm_num]
  congr 1
  simp only [sq,mix,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem sharp_kernel_eval (B : Box) (c C : ℝ) :
    (∑ m, ∑ n, sharp B.p B.X m * sharp B.p B.X n *
      (c * Squarefree.kernel B.p C m n)) =
      c * (C * B.normalizer + logTerm B.p B.X) := by
  rw [Box.normalizer,← Squarefree.quadratic B.p B.prime_gt]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The second moment in §10 for the empty set of local tests.
The trace correction here is the signed, finite error before taking bounds. -/
theorem sharp_second_mean (J : Instance) {a : ℝ} (ha : 0 < a) (H : SecondStart.Hecke) :
    let B := box J ∅ a
    mean J.F (fun i => (B.value i)^2) =
      B.sizeRatio * (Cq J / log (K J)) + B.logRatio +
      Cost.rawCorrection {1} (fun _ => 1) (sharpSeq B) (sharpSeq B) J 1 a /
        (4*B.normalizer^2) := by
  intro B
  have hl := (Real.log_pos (weight_gt J)).ne'
  have hh := (B.normalizer_pos (valid J ∅ ha)).ne'
  have hc : B.c = cq J.D := empty_test_factor J
  change mean B.J.F (fun i => (B.value i)^2) = _
  rw [sharp_second_expand]
  simp_rw [sharp_atom_pair B rfl H,square_kernel,mul_add,sum_add_distrib]
  rw [sharp_kernel_eval,← sharp_regroup J ∅ ha,Box.sizeRatio,Box.logRatio,hc]
  change (4 * cq J.D * (Cq J * B.normalizer + _) + _) / _ =
    cq J.D * log (K J) / B.normalizer * _ + _ + _
  rw [add_div]
  congr 1
  field_simp
  ring

end QuadraticTwists.Arithmetic.Sieve
