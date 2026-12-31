import Mathlib.NumberTheory.NumberField.Embeddings
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Module.Hom
import Mathlib.Tactic.Ring

/-! §7. Evaluate the negative logarithm on the archimedean section
of the torus quotient. The normalized local exponent is one at each
real place and two at each complex place. The finite factors are one. -/

namespace Manin
open NumberField

variable (F : Type*) [Field F] [NumberField F]

theorem torus_degree_log (t : ℝ) (k : ℤ) :
    -Real.log (∏ v : InfinitePlace F,
      |Real.exp (-t / (Module.finrank ℚ F : ℝ)) ^ k| ^ v.mult) = t * (k : ℝ) := by
  have hd : (Module.finrank ℚ F : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (show 0 < Module.finrank ℚ F from Module.finrank_pos).ne'
  rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, Real.log_pow, Real.log_abs,
    Real.log_zpow, Real.log_exp]
  calc
    _ = (k : ℝ) * (t / (Module.finrank ℚ F : ℝ) * (Module.finrank ℚ F : ℝ)) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ hd, mul_comm]

variable {ι : Type*}

theorem torus_degree_log_prod (s : Finset ι) (t : ι → ℝ) (k : ι → ℤ) :
    -Real.log (∏ v : InfinitePlace F,
      |∏ i ∈ s, Real.exp (-t i / (Module.finrank ℚ F : ℝ)) ^ k i| ^ v.mult) =
      ∑ i ∈ s, t i * (k i : ℝ) := by
  rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, Real.log_pow, Real.log_abs,
    Real.log_prod s (fun i => Real.exp (-t i / (Module.finrank ℚ F : ℝ)) ^ k i)
      (fun _ _ => zpow_ne_zero _ (Real.exp_pos _).ne'),
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := torus_degree_log F (t i) (k i)
  rwa [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, Real.log_pow, Real.log_abs] at h

/-- A restricted cocharacter is an integer-valued additive functional
on the rational character lattice. Evaluation recovers each coordinate
of the real linear combination of those functionals. -/
theorem torus_degree_coordinate {M : Type*} [AddCommGroup M]
    (s : Finset ι) (t : ι → ℝ) (lam : ι → M →+ ℤ) (m : M) :
    -Real.log (∏ v : InfinitePlace F,
      |∏ i ∈ s, Real.exp (-t i / (Module.finrank ℚ F : ℝ)) ^ (lam i m)| ^ v.mult) =
      (∑ i ∈ s, t i • (Int.castAddHom ℝ).comp (lam i)) m := by
  rw [torus_degree_log_prod F s t (fun i => lam i m)]
  exact (map_sum (AddMonoidHom.eval m)
    (fun i => t i • (Int.castAddHom ℝ).comp (lam i)) s).symm

end Manin
