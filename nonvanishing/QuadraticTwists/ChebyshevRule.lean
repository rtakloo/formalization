import QuadraticTwists.ModelBase
import QuadraticTwists.Poisson

/-! # An exact one-dimensional rule for the finite Sato–Tate model

The nodes come from the full circle. Using weights proportional to
sin² preserves the recurrence at the endpoints without any division. -/
noncomputable section
namespace QuadraticTwists.Typical
open Finset Real
namespace ChebyshevRule

def angle {n : ℕ} (i : Fin n) := 2*π*i.val/n

theorem cosine_sum {n k : ℕ} (hk : 0 < k) (hn : k < n) :
    (∑ i : Fin n, cos ((k:ℝ)*angle i)) = 0 := by
  have hd : ¬ (n:ℤ) ∣ (k:ℤ) := fun h =>
    (not_le.mpr hn) (Nat.le_of_dvd hk (Int.natCast_dvd_natCast.mp h))
  have hr := Poisson.roots_sum (hk.trans hn) (k:ℤ)
  rw [if_neg hd] at hr
  have he (i : Fin n) : Complex.exp (2*π*Complex.I*(↑(k:ℤ):ℂ)/n)^i.val =
      Complex.exp (((k*angle i:ℝ):ℂ)*Complex.I) := by
    rw [← Complex.exp_nat_mul]
    unfold angle
    push_cast
    congr 1
    ring
  simp_rw [he] at hr
  simpa only [Complex.re_sum,Complex.exp_ofReal_mul_I_re,Complex.zero_re] using
    congrArg Complex.re hr

theorem sine_U (x : ℝ) (k : ℕ) :
    sin x * U k (2*cos x) = sin (((k:ℝ)+1)*x) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [U]
  | one =>
    rw [U,Nat.cast_one,one_add_one_eq_two,Real.sin_two_mul]
    ring
  | more k h₀ h₁ =>
    rw [U, mul_sub, mul_left_comm (sin x) (2*cos x),h₁,h₀]
    push_cast
    rw [show ((k:ℝ)+2+1)*x = (k+1+1)*x+x by ring,
      show ((k:ℝ)+1)*x = (k+1+1)*x-x by ring,sin_add,sin_sub]
    ring

theorem cosine_difference (x : ℝ) (k : ℕ) :
    2 * sin x ^ 2 * U k (2*cos x) =
      cos ((k:ℝ)*x) - cos (((k+2:ℕ):ℝ)*x) := by
  rw [show 2*sin x ^ 2 * U k (2*cos x) =
    2 * sin x * (sin x * U k (2*cos x)) by ring,sine_U]
  push_cast
  rw [show (k:ℝ)*x = (k+1)*x-x by ring,
    show ((k:ℝ)+2)*x = (k+1)*x+x by ring,cos_sub,cos_add]
  ring

def mass {n : ℕ} (i : Fin n) := 2 * sin (angle i)^2 / n

theorem moment {n : ℕ} (k : ℕ) :
    (∑ i : Fin n, mass i * U k (2*cos (angle i))) =
      ((∑ i : Fin n, cos ((k:ℝ)*angle i)) -
        ∑ i : Fin n, cos (((k+2:ℕ):ℝ)*angle i)) / n := by
  simp_rw [mass,div_mul_eq_mul_div,cosine_difference]
  rw [← sum_div,sum_sub_distrib]

def law {n : ℕ} (hn : 2 < n) : Law n where
  w := mass
  nonneg := fun i => by unfold mass; positivity
  total := by
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have ht := moment (n := n) 0
    rw [cosine_sum (show 0 < 0+2 by decide) hn] at ht
    simpa [U,hn'] using ht

end ChebyshevRule

open ChebyshevRule

theorem one_quadrature : OneQuadrature := by
  intro N
  refine ⟨N+4,law (by omega),fun i => 2*cos (angle i),?_,?_⟩
  · intro i
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
  · intro k hk
    obtain ⟨ha,hb⟩ := mem_Icc.mp hk
    change (∑ i : Fin (N+4), mass i * U k (2*cos (angle i))) = 0
    rw [moment,cosine_sum ha (by omega),cosine_sum (show 0 < k+2 by omega) (by omega),
      sub_zero,zero_div]

end QuadraticTwists.Typical
