import Manin.UnitaryDyadicWordBound
import Manin.UnitaryDyadicDifferences
import Mathlib.Algebra.Group.ForwardDiff

/-! Provisional A201, §29 (v1 lines 6855–6863). Identify the recursive
signed-word difference with Mathlib's forward-difference iteration and
apply the rising-factorial polynomial identity. The realization of the
polynomial and word set by the manuscript's unipotent reduction remains
an independent input. -/

namespace Manin

open Function

/-- The recursive difference used for word counting agrees pointwise with
Mathlib's iterated unit forward difference. -/
theorem unitary_iter_diff_eq_fwdDiff {F V : Type*} [Field F] [AddCommGroup V]
    (ψ : F → V) (k : ℕ) (t : F) :
    unitaryIterDiff (fun u : F ↦ u + 1) ψ k t =
      ((fwdDiff (1 : F))^[k] ψ) t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    change unitaryIterDiff (fun u : F ↦ u + 1) ψ k (t + 1) -
        unitaryIterDiff (fun u : F ↦ u + 1) ψ k t = _
    rw [ih (t + 1), ih t, iterate_succ_apply']
    rfl

/-- The power-basis polynomial identity and the signed-word bound give a
representative of every scalar multiple of the top coefficient. -/
theorem unitary_power_leading_word {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V]
    (S : Set V) (K m : ℕ) (hm : 0 < m) (v : ℕ → V)
    (hS : ∀ z ∈ S, -z ∈ S)
    (hψ : ∀ t : F,
      UnitaryBoundedAddWord S K (unitaryPowerVectorPolynomial m v t))
    (hfactorial : (m.factorial : F) ≠ 0)
    (s : F) : UnitaryBoundedAddWord S (2 ^ m * K) (s • v m) := by
  apply unitary_leading_scalar_word S K m hm
    (unitaryPowerVectorPolynomial m v) (v m) hS hψ ?_ ?_ s
  · exact hfactorial
  · intro t
    rw [unitary_iter_diff_eq_fwdDiff, unitary_iter_diff_eq_fwdDiff]
    exact unitary_dyadic_power_polynomial_difference m hm v t

end Manin
