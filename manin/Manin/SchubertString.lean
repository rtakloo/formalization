import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Module.LinearMap.Basic

/-! Corollary 12.1. A transverse coordinate is computed on the
negative root curve. The dual weight coordinate kills earlier terms
of the root string. A change of local frame is harmless at the origin. -/
namespace Manin
open Polynomial

variable {K V T : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem schubert_weight_zero (a : T → V →ₗ[K] V) (f : V →ₗ[K] K) (v : V)
    (χ ψ : T → K) (hv : ∀ t, a t v = χ t • v)
    (hf : ∀ t x, f (a t x) = ψ t * f x) (h : χ ≠ ψ) : f v = 0 := by
  by_contra hn
  apply h
  funext t
  apply mul_right_cancel₀ hn
  simpa only [hv, map_smul, smul_eq_mul] using hf t v

theorem schubert_string (a : T → V →ₗ[K] V) (f : V →ₗ[K] K) (v : ℕ → V)
    (χ : ℕ → T → K) (n : ℕ) (p : K[X])
    (hv : ∀ j < n, ∀ t, a t (v j) = χ j t • v j)
    (hf : ∀ t x, f (a t x) = χ n t * f x)
    (hd : ∀ j < n, χ j ≠ χ n)
    (hc : ∀ j ≤ n, p.coeff j = f (v j)) (hn : f (v n) ≠ 0) :
    p ≠ 0 ∧ p.natTrailingDegree = n := by
  have h : p.coeff n ≠ 0 := by rw [hc n le_rfl]; exact hn
  have hp : p ≠ 0 := by intro h0; exact h (by rw [h0,coeff_zero])
  refine ⟨hp,le_antisymm (natTrailingDegree_le_of_ne_zero h) (le_natTrailingDegree hp ?_)⟩
  intro j hj
  rw [hc j hj.le]
  exact schubert_weight_zero a f (v j) (χ j) (χ n) (hv j hj) hf (hd j hj)

theorem schubert_transverse {p q u w : K[X]} (hp : p ≠ 0) (hu : u.coeff 0 ≠ 0)
    (hw : w.coeff 0 ≠ 0) (he : p * u = q * w) :
    q ≠ 0 ∧ q.natTrailingDegree = p.natTrailingDegree := by
  have h₁ : u ≠ 0 := by intro h; exact hu (by rw [h,coeff_zero])
  have h₂ : w ≠ 0 := by intro h; exact hw (by rw [h,coeff_zero])
  have hq : q ≠ 0 := by
    intro h
    exact mul_ne_zero hp h₁ (by rw [he,h,zero_mul])
  have hd := congrArg natTrailingDegree he
  rw [natTrailingDegree_mul hp h₁,natTrailingDegree_mul hq h₂,
    Nat.eq_zero_of_le_zero (natTrailingDegree_le_of_ne_zero hu),
    Nat.eq_zero_of_le_zero (natTrailingDegree_le_of_ne_zero hw),add_zero,add_zero] at hd
  exact ⟨hq,hd.symm⟩

end Manin
