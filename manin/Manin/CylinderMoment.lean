import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic

/-! §6.1, Step 3. Keep the chosen places fixed and sum the induction
limits for the squared functions on the finitely many cylinders. -/

namespace Manin

open MeasureTheory Filter Topology

variable {J Y : Type*} [Fintype J] {Ω : J → Set Y}

/-- At any point only its own cylinder contributes to the finite sum. -/
theorem cylinder_indicator_sum (hpart : ∀ z, ∃! j, z ∈ Ω j)
    (k : J → ℝ) (g : Y → ℝ) (z : Y) {r : ℝ} (hr : ∀ j, z ∈ Ω j → r = k j * g z) :
    r = ∑ j, k j * (Ω j).indicator g z := by
  obtain ⟨j,hj,hu⟩ := hpart z
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j), Set.indicator_of_mem hj]
  · exact hr j hj
  · intro i _ hij
    have hi : z ∉ Ω i := fun hi => hij (hu i hi)
    rw [Set.indicator_of_not_mem hi, mul_zero]

variable [MeasurableSpace Y] {μ : Measure Y} {b : Y → ℝ}

/-- Integrating the piecewise constant coefficient against any integrable test. -/
theorem integral_cylinder_weight (hpart : ∀ z, ∃! j, z ∈ Ω j)
    (hm : ∀ j, MeasurableSet (Ω j)) {k : J → ℝ}
    (hb : ∀ z j, z ∈ Ω j → b z = k j) {g : Y → ℝ} (hg : Integrable g μ) :
    Integrable (fun z => b z * g z) μ ∧
      (∫ z, b z * g z ∂μ) = ∑ j, k j * ∫ z in Ω j, g z ∂μ := by
  let w (j : J) (z : Y) := k j * (Ω j).indicator g z
  have hw (j : J) : Integrable (w j) μ := (hg.indicator (hm j)).const_mul (k j)
  have he : (fun z => b z * g z) = fun z => ∑ j, w j z := by
    exact funext fun z => cylinder_indicator_sum hpart k g z fun j hj => by rw [hb z j hj]
  rw [he]
  refine ⟨integrable_finset_sum _ (fun j _ => hw j), ?_⟩
  rw [integral_finset_sum _ (fun j _ => hw j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold w
  rw [integral_const_mul, integral_indicator (hm j)]

variable {ι D X : Type*} [MeasurableSpace D] [MeasurableSpace X]
    {ν : ι → Measure D} {l : Filter ι} {π : Measure X} {x : D → X} {y : D → Y}
    {G : J → X → ℂ} {φ : Y → ℂ} {F : D → ℂ} {c : ℝ}

/-- The induction hypothesis is used only on the individual cylinder tests. -/
theorem tendsto_cylinder_moment (hpart : ∀ z, ∃! j, z ∈ Ω j)
    (hm : ∀ j, MeasurableSet (Ω j))
    (hF : ∀ d j, y d ∈ Ω j → F d = G j (x d) * φ (y d))
    (hb : ∀ z j, z ∈ Ω j → b z = ∫ w, ‖G j w‖ ^ 2 ∂π)
    (hφ : Integrable (fun z => ‖φ z‖ ^ 2) μ)
    (hi : ∀ᶠ i in l, ∀ j, Integrable (fun d =>
      ‖G j (x d)‖ ^ 2 * (Ω j).indicator (fun z => ‖φ z‖ ^ 2) (y d)) (ν i))
    (ht : ∀ j, Tendsto (fun i => ∫ d,
      ‖G j (x d)‖ ^ 2 * (Ω j).indicator (fun z => ‖φ z‖ ^ 2) (y d) ∂ν i) l
      (𝓝 (c * (∫ w, ‖G j w‖ ^ 2 ∂π) * (∫ z in Ω j, ‖φ z‖ ^ 2 ∂μ)))) :
    Tendsto (fun i => ∫ d, ‖F d‖ ^ 2 ∂ν i) l (𝓝 (c * ∫ z, b z * ‖φ z‖ ^ 2 ∂μ)) := by
  let T (j : J) (d : D) := ‖G j (x d)‖ ^ 2 * (Ω j).indicator (fun z => ‖φ z‖ ^ 2) (y d)
  have he : (fun d => ‖F d‖ ^ 2) = fun d => ∑ j, T j d := by
    refine funext fun d => cylinder_indicator_sum hpart (fun j => ‖G j (x d)‖ ^ 2)
      (fun z => ‖φ z‖ ^ 2) (y d) fun j hj => ?_
    rw [hF d j hj, norm_mul, mul_pow]
  have hlim : Tendsto (fun i => ∑ j, ∫ d, T j d ∂ν i) l
      (𝓝 (∑ j, c * (∫ w, ‖G j w‖ ^ 2 ∂π) * (∫ z in Ω j, ‖φ z‖ ^ 2 ∂μ))) :=
    tendsto_finset_sum _ fun j _ => ht j
  rw [(integral_cylinder_weight hpart hm hb hφ).2, Finset.mul_sum]
  simp_rw [← mul_assoc]
  apply hlim.congr'
  filter_upwards [hi] with i hi'
  rw [he, integral_finset_sum _ (fun j _ => show Integrable (T j) (ν i) from hi' j)]

end Manin
