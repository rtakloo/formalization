import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Provisional A201, §29 (v1 lines 6855–6863). Iterated forward
differences double a bounded additive word length at each step. This is
an abstract signed-word statement: the geometric realization of the
word set and the polynomial difference identity are separate inputs. -/

namespace Manin

variable {V T : Type*} [AddCommGroup V]

/-- A representation as at most `K` letters from an additive set. -/
def UnitaryBoundedAddWord (S : Set V) (K : ℕ) (v : V) : Prop :=
  ∃ l : List V, l.length ≤ K ∧ (∀ x ∈ l, x ∈ S) ∧ l.sum = v

/-- Iterated forward difference along an arbitrary step map. -/
def unitaryIterDiff (step : T → T) (ψ : T → V) : ℕ → T → V
  | 0 => ψ
  | k + 1 => fun t ↦ unitaryIterDiff step ψ k (step t) - unitaryIterDiff step ψ k t

private theorem unitary_word_add {S : Set V} {K L : ℕ} {x y : V}
    (hx : UnitaryBoundedAddWord S K x) (hy : UnitaryBoundedAddWord S L y) :
    UnitaryBoundedAddWord S (K + L) (x + y) := by
  obtain ⟨l, hl, hSl, hsuml⟩ := hx
  obtain ⟨r, hr, hSr, hsumr⟩ := hy
  refine ⟨l ++ r, ?_, ?_, ?_⟩
  · simp only [List.length_append]
    exact Nat.add_le_add hl hr
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hSl z hz
    · exact hSr z hz
  · simp [hsuml, hsumr]

private theorem unitary_word_neg {S : Set V} {K : ℕ} {x : V}
    (hS : ∀ z ∈ S, -z ∈ S) (hx : UnitaryBoundedAddWord S K x) :
    UnitaryBoundedAddWord S K (-x) := by
  obtain ⟨l, hl, hSl, hsuml⟩ := hx
  refine ⟨l.map Neg.neg, ?_, ?_, ?_⟩
  · simpa using hl
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    exact hS w (hSl w hw)
  · have hneg (u : List V) : (u.map Neg.neg).sum = -u.sum := by
      induction u with
      | nil => simp
      | cons z zs ih => simp [ih, neg_add_rev, add_comm]
    rw [hneg, hsuml]

private theorem unitary_word_sub {S : Set V} {K L : ℕ} {x y : V}
    (hS : ∀ z ∈ S, -z ∈ S)
    (hx : UnitaryBoundedAddWord S K x) (hy : UnitaryBoundedAddWord S L y) :
    UnitaryBoundedAddWord S (K + L) (x - y) := by
  simpa [sub_eq_add_neg] using unitary_word_add hx (unitary_word_neg hS hy)

/-- A `k`-fold difference uses at most `2^k` signed copies of the
original bounded words. -/
theorem unitary_iter_diff_word (S : Set V) (K k : ℕ) (step : T → T) (ψ : T → V)
    (hS : ∀ z ∈ S, -z ∈ S)
    (hψ : ∀ t, UnitaryBoundedAddWord S K (ψ t)) (t : T) :
    UnitaryBoundedAddWord S (2 ^ k * K) (unitaryIterDiff step ψ k t) := by
  induction k generalizing t with
  | zero => simpa [unitaryIterDiff] using hψ t
  | succ k ih =>
    have h := unitary_word_sub hS (ih (step t)) (ih t)
    convert h using 1
    simp [unitaryIterDiff, pow_succ]
    ring

/-- Subtracting two `(m−1)`-fold differences yields a `2^m K` signed
word. In an application the independent polynomial identity identifies
this difference with `m! · t · Ψₘ`. -/
theorem unitary_difference_pair_word (S : Set V) (K k : ℕ)
    (step : T → T) (ψ : T → V)
    (hS : ∀ z ∈ S, -z ∈ S)
    (hψ : ∀ t, UnitaryBoundedAddWord S K (ψ t)) (t t₀ : T) :
    UnitaryBoundedAddWord S (2 ^ (k + 1) * K)
      (unitaryIterDiff step ψ k t - unitaryIterDiff step ψ k t₀) := by
  have h := unitary_word_sub hS
    (unitary_iter_diff_word S K k step ψ hS hψ t)
    (unitary_iter_diff_word S K k step ψ hS hψ t₀)
  convert h using 1
  simp only [pow_succ]
  ring

/-- The conditional leading-coefficient application. The polynomial
difference identity is a separate input. Dividing the parameter by `m!`
represents every scalar multiple of its leading coefficient. -/
theorem unitary_leading_scalar_word {F : Type*} [Field F] [Module F V]
    (S : Set V) (K m : ℕ) (hm : 0 < m)
    (ψ : F → V) (lead : V) (hS : ∀ z ∈ S, -z ∈ S)
    (hψ : ∀ t, UnitaryBoundedAddWord S K (ψ t))
    (hfactorial : (Nat.factorial m : F) ≠ 0)
    (hdiff : ∀ t : F,
      unitaryIterDiff (fun u : F ↦ u + 1) ψ (m - 1) t -
        unitaryIterDiff (fun u : F ↦ u + 1) ψ (m - 1) 0 =
          ((Nat.factorial m : F) * t) • lead)
    (s : F) : UnitaryBoundedAddWord S (2 ^ m * K) (s • lead) := by
  let t := s / (Nat.factorial m : F)
  have ht : (Nat.factorial m : F) * t = s := by
    dsimp [t]
    field_simp
  have h := unitary_difference_pair_word S K (m - 1)
    (fun u : F ↦ u + 1) ψ hS hψ t 0
  rw [hdiff t, ht] at h
  simpa [Nat.sub_add_cancel hm] using h

end Manin
