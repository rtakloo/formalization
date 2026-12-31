import Manin.PadicNumerator
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Algebra.Polynomial.Div

/-! Lemma 6.3. On the centered disk the numerator may be specified as
a pointwise limit of integral polynomials, for example by Taylor sums. -/
namespace Manin
open Filter Topology Set
variable {p : ℕ} [Fact p.Prime] {b : ℤ_[p] → ℤ_[p]}

theorem padic_numerator_of_dvd
    (h : ∀ w z : ℤ_[p], p * w - p * z ∣ b (p * w) - b (p * z)) :
    PadicNumerator b := by
  intro R _ π w z he
  obtain ⟨u,hu⟩ := h w z
  rw [← sub_eq_zero, ← map_sub, hu, map_mul, map_sub, he, sub_self, zero_mul]

theorem padic_numerator_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    (P : ι → Polynomial ℤ_[p])
    (h : ∀ w : ℤ_[p], Tendsto (fun i => (P i).eval (p * w)) l (𝓝 (b (p * w)))) :
    PadicNumerator b := by
  apply padic_numerator_of_dvd
  intro w z
  have hc : IsClosed {x : ℤ_[p] | p * w - p * z ∣ x} := by
    have he : {x : ℤ_[p] | p * w - p * z ∣ x} =
        range (fun y : ℤ_[p] => (p * w - p * z) * y) := by
      ext x
      exact ⟨fun ⟨u,hu⟩ => ⟨u,hu.symm⟩,fun ⟨u,hu⟩ => ⟨u,hu.symm⟩⟩
    rw [he]
    exact (isCompact_range (continuous_const.mul continuous_id)).isClosed
  exact hc.mem_of_tendsto ((h w).sub (h z))
    (Eventually.of_forall fun i => Polynomial.sub_dvd_eval_sub _ _ (P i))

theorem padic_numerator_series (a : ℕ → ℤ_[p])
    (h : ∀ w : ℤ_[p], HasSum (fun n => a n * (p * w) ^ n) (b (p * w))) :
    PadicNumerator b := by
  refine padic_numerator_limit (l := atTop)
    (fun s : Finset ℕ => ∑ n ∈ s, Polynomial.C (a n) * Polynomial.X ^ n) ?_
  intro w
  simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  exact h w

end Manin
