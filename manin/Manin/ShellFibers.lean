import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Fintype.Units
import Mathlib.Tactic.FieldSimp

/-! Lemma 6.3. At a good residue point the inverse-power map has at
most m preimages. Only a one-way implication on each coset is needed. -/

namespace Manin
open Polynomial MeasureTheory
open scoped Classical

variable {k : Type*} [Field k] [Fintype k] {m : ℕ} {a : k}

theorem card_inverse_power_fiber (ha : a ≠ 0) (hm : 0 < m) (b : k) :
    (Finset.univ.filter (fun w : kˣ => a * ((w⁻¹ : kˣ) : k) ^ m = b)).card ≤ m := by
  let W := Finset.univ.filter (fun w : kˣ => a * ((w⁻¹ : kˣ) : k) ^ m = b)
  let f : kˣ → k := fun w => (w⁻¹ : kˣ)
  have hf : Function.Injective f := by intro u v h; exact inv_injective (Units.ext h)
  have hs : W.image f ⊆ ((X ^ m - C (b/a)).roots.toFinset) := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    rw [Multiset.mem_toFinset, mem_roots (X_pow_sub_C_ne_zero hm _), IsRoot.def,
      eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero,eq_div_iff ha,mul_comm]
    exact (Finset.mem_filter.mp hw).2
  rw [← Finset.card_image_of_injective W hf]
  exact (Finset.card_le_card hs).trans
    ((Multiset.toFinset_card_le _).trans (card_roots_X_pow_sub_C hm _))

variable {D : Type*} [MeasurableSpace D] {μ : Measure D} [IsFiniteMeasure μ]
    {T S : Set D} {w : D → kˣ}

theorem measure_inverse_power_fiber (ha : a ≠ 0) (hm : 0 < m) (b : k)
    (hW : ∀ t, μ.real {x ∈ T | w x = t} ≤ μ.real T / Fintype.card kˣ)
    (hS : ∀ x ∈ S ∩ T, a * (((w x)⁻¹ : kˣ) : k) ^ m = b) :
    μ.real (S ∩ T) ≤ m * (μ.real T / Fintype.card kˣ) := by
  let W := Finset.univ.filter (fun t : kˣ => a * ((t⁻¹ : kˣ) : k) ^ m = b)
  let U := fun t => {x ∈ T | w x = t}
  have hs : S ∩ T ⊆ ⋃ t ∈ W, U t := by
    intro x hx
    exact Set.mem_iUnion₂.mpr ⟨w x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hS x hx⟩,hx.2,rfl⟩
  calc
    _ ≤ ∑ t ∈ W, μ.real (U t) :=
      (measureReal_mono hs).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ _t ∈ W, μ.real T / Fintype.card kˣ := Finset.sum_le_sum (fun t _ => hW t)
    _ = (W.card : ℝ) * (μ.real T / Fintype.card kˣ) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_inverse_power_fiber ha hm b))
      (div_nonneg measureReal_nonneg (Nat.cast_nonneg _))

end Manin
