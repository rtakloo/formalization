import QuadraticTwists.DiffTraceKernel

/-! # Smoothness of the differentiated weights of §21

The weight of §21.1 is a vertical Mellin integral in the logarithm of its
argument.  Differentiating under the integral once gives the next
integral of the family, so on the positive axis the weight has
derivatives of every order: each one is again a member of the family,
divided by the point.  This is the input the double Poisson kernel of
§21.1 needs. -/
noncomputable section
namespace QuadraticTwists.DiffTrace.WeightSmooth
open Arithmetic Arithmetic.MellinBounds Set Real Sieve
open scoped ContDiff

variable (I : Instance) {T a : ℝ}

/-- The derivative in the argument, not in the logarithm. -/
theorem log_deriv (ht : 1 ≤ T) (ha : 1/T ≤ |a|) (hp : 0 < ell I+a) (j d : ℕ)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => (vertical I T j a d (Real.log y)).re)
      ((vertical I T j a (d+1) (Real.log x)).re * x⁻¹) x :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (Real.log x)
    (vertical_diff I ht ha hp j d (Real.log x))).comp x (Real.hasDerivAt_log hx.ne')

/-- Every member of the family is smooth on the positive axis. -/
theorem log_smooth (ht : 1 ≤ T) (ha : 1/T ≤ |a|) (hp : 0 < ell I+a) (j d : ℕ) :
    ContDiffOn ℝ ∞ (fun y => (vertical I T j a d (Real.log y)).re) (Ioi 0) := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing d with
  | zero =>
      rw [Nat.cast_zero, contDiffOn_zero]
      exact fun x hx => ((log_deriv I ht ha hp j d hx).continuousAt).continuousWithinAt
  | succ n ih =>
      rw [show ((n+1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; ring_nf]
      refine (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mpr
        ⟨fun x hx => ((log_deriv I ht ha hp j d hx).differentiableAt).differentiableWithinAt,
          fun h => absurd h (by simp), ?_⟩
      have heq : EqOn (deriv (fun y => (vertical I T j a d (Real.log y)).re))
          (fun x => (vertical I T j a (d+1) (Real.log x)).re * x⁻¹) (Ioi 0) :=
        fun x hx => (log_deriv I ht ha hp j d hx).deriv
      exact ContDiffOn.congr ((ih (d+1)).mul (contDiffOn_id.inv fun x hx => ne_of_gt hx)) heq

/-- **The weight is smooth on the positive axis.** -/
theorem weighted_smooth (ht : 1 ≤ T) (ha : 1/T ≤ |a|) (hp : 0 < ell I+a) (j : ℕ) :
    ContDiffOn ℝ ∞ (weighted I T j a) (Ioi 0) :=
  log_smooth I ht ha hp j 0

theorem weighted_smoothAt (ht : 1 ≤ T) (ha : 1/T ≤ |a|) (hp : 0 < ell I+a) (j : ℕ)
    {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ ∞ (weighted I T j a) x :=
  (weighted_smooth I ht ha hp j).contDiffAt (Ioi_mem_nhds hx)

/-- The shifted weight of the double Poisson kernel, at the line two. -/
theorem weight_two (ht : 1 ≤ T) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ ∞ (weighted I T j 2) x := by
  refine weighted_smoothAt I ht ?_ (by linarith [ell_pos I]) j hx
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hT : 0 < T := by linarith
  rw [div_le_iff₀ hT]
  linarith

end QuadraticTwists.DiffTrace.WeightSmooth
