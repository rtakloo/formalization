import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Clopen
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! §2. Finite character orthogonality for Brauer evaluations.
The choice of the finite group and the arithmetic evaluation laws are inputs. -/

namespace Manin

open Set MeasureTheory

variable {A B : Type*}

/-- Points on which every evaluation is trivial. -/
def brauerSet (ev : B → A → ℂ) : Set A := {a | ∀ c, ev c a = 1}

theorem brauer_card_pos (B : Type*) [Fintype B] [AddCommGroup B] :
    0 < (Fintype.card B : ℝ) := by
  exact_mod_cast (Fintype.card_pos (α := B))

variable [Fintype B] [AddCommGroup B] {ev : B → A → ℂ}

/-- Summing the evaluations gives the group order times the indicator. -/
theorem sum_brauer_eval (he0 : ∀ a, ev 0 a = 1)
    (headd : ∀ c d a, ev (c + d) a = ev c a * ev d a) (a : A) :
    (∑ c, ev c a) = (brauerSet ev).indicator (fun _ => (Fintype.card B : ℂ)) a := by
  classical
  let χ : AddChar B ℂ := ⟨fun c => ev c a, he0 a, fun c d => headd c d a⟩
  have htriv : χ = 0 ↔ a ∈ brauerSet ev := by
    constructor
    · intro h c
      change χ c = 1
      rw [h, AddChar.zero_apply]
    · intro h
      exact AddChar.ext _ _ fun c => h c
  change (∑ c, χ c) = _
  rw [AddChar.sum_eq_ite]
  by_cases h : a ∈ brauerSet ev
  · rw [if_pos (htriv.mpr h), indicator_of_mem h]
  · rw [if_neg (mt htriv.mp h), indicator_of_not_mem h]

/-- The sum detects the open locus where all characters are trivial. -/
theorem isClopen_brauerSet [TopologicalSpace A] (he0 : ∀ a, ev 0 a = 1)
    (headd : ∀ c d a, ev (c + d) a = ev c a * ev d a)
    (hc : ∀ c, Continuous (ev c)) : IsClopen (brauerSet ev) := by
  constructor
  · unfold brauerSet
    rw [setOf_forall]
    exact isClosed_iInter fun c => isClosed_eq (hc c) continuous_const
  · have hsum : Continuous (fun a => ∑ c, ev c a) :=
      continuous_finset_sum _ fun c _ => hc c
    have hn : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hs : brauerSet ev = Function.support (fun a => ∑ c, ev c a) := by
      ext a
      rw [Function.mem_support, sum_brauer_eval he0 headd]
      by_cases h : a ∈ brauerSet ev <;> simp [h, hn]
    rw [hs]
    exact hsum.isOpen_support

/-- Weighted integration of the finite character sum on a preimage.
Only the preimage needs to be measurable. -/
theorem sum_integral_brauer {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {ξ : Y → A} {f : Y → ℂ} (he0 : ∀ a, ev 0 a = 1)
    (headd : ∀ c d a, ev (c + d) a = ev c a * ev d a)
    (hs : MeasurableSet (ξ ⁻¹' brauerSet ev))
    (hi : ∀ c, Integrable (fun y => f y * ev c (ξ y)) μ) :
    (∑ c, ∫ y, f y * ev c (ξ y) ∂μ) =
      (Fintype.card B : ℂ) * ∫ y in ξ ⁻¹' brauerSet ev, f y ∂μ := by
  rw [← integral_finset_sum _ (fun c _ => hi c), ← integral_indicator hs, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [← Finset.mul_sum, sum_brauer_eval he0 headd]
  by_cases h : ξ y ∈ brauerSet ev <;> simp [Set.indicator, h, mul_comm]

end Manin
