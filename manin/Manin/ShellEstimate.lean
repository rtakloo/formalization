import Manin.ShellCells
import Manin.ShellAverage
import Manin.ShellFibers

/-! Lemma 6.3. Combine the good reduction point estimates, allowing
an exceptional set of relative size at most C/p. -/

namespace Manin
open MeasureTheory Set
open scoped Classical

variable {D I B k : Type*} [MeasurableSpace D] {μ : Measure D} [IsProbabilityMeasure μ]
    [AddGroup B] {O : AddSubgroup B} {f : D → B} {θ : B → ℂ}
    [Field k] [Fintype k]
    {J : Finset I} {T : I → Set D} {C p : ℝ} {m : ℕ}

set_option maxHeartbeats 600000 in
theorem shell_coset_estimate (hp : 2 ≤ p) (hk : (Fintype.card k : ℝ) = p)
    (hm : 0 < m) (hd : Set.PairwiseDisjoint (↑J) T)
    (hT : ∀ i ∈ J, MeasurableSet (T i)) (hb : μ.real (⋃ i ∈ J, T i)ᶜ ≤ C / p)
    (hw : ∀ i ∈ J, ∃ (w : D → kˣ) (a : k), a ≠ 0 ∧
      (∀ t, μ.real {x ∈ T i | w x = t} ≤ μ.real (T i) / Fintype.card kˣ) ∧
      ∀ u, ∃ b, ∀ x, f x - u ∈ O → x ∈ T i → a * (((w x)⁻¹ : kˣ) : k) ^ m = b)
    (u : B) :
    μ.real {x | f x - u ∈ O} ≤ (C + 2*m)/p := by
  classical
  have hc : 0 ≤ (m : ℝ) / (p-1) := div_nonneg (Nat.cast_nonneg m) (by linarith only [hp])
  refine (shell_prob_bound (S := {x | f x - u ∈ O}) hd hT hb hc ?_).trans
    (shell_common_rate (C := C) (b := m) hp (Nat.cast_nonneg m)).1
  intro i hi
  obtain ⟨w,a,ha,hwt,hu⟩ := hw i hi
  obtain ⟨b,he⟩ := hu u
  refine (measure_inverse_power_fiber (S := {x | f x - u ∈ O}) ha hm b hwt
    (fun x hx => he x hx.1 hx.2)).trans_eq ?_
  rw [Fintype.card_units, Nat.cast_sub Fintype.card_pos,Nat.cast_one,hk,
    ← mul_div_assoc,div_mul_eq_mul_div]

omit [AddGroup B] in
theorem shell_phase_estimate (hp : 2 ≤ p) (hlarge : 2 * (C + 2) ≤ p)
    (hd : Set.PairwiseDisjoint (↑J) T) (hT : ∀ i ∈ J, MeasurableSet (T i))
    (hb : μ.real (⋃ i ∈ J, T i)ᶜ ≤ C / p)
    (hi : Integrable (fun x => θ (f x)) μ) (h1 : ∀ x, ‖θ (f x)‖ ≤ 1)
    (he : ∀ i ∈ J, ‖∫ x in T i, θ (f x) ∂μ‖ ≤ 1/(p-1) * μ.real (T i)) :
    ‖∫ x, θ (f x) ∂μ‖ ≤ 1/2 := by
  obtain ⟨h,h'⟩ := shell_common_rate (C := C) hp (show (0:ℝ) ≤ 1 by norm_num)
  exact (shell_integral_bound hd hT hb (by exact div_nonneg zero_le_one (by linarith))
    hi h1 he).trans (h.trans (h' (by simpa using hlarge)))

end Manin
