import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Indicator
import Mathlib.Logic.Function.DependsOn

/-! §6.1, Steps 1 and 3. A nontrivial central eigenvalue forces zero
mean. Taking the absolute square removes every unit phase. -/

namespace Manin

open MeasureTheory

variable {G X Y : Type*} {Φ : X → ℂ} {s : X → X} {a : ℂ}
    {A : G → X → X} {χ : G → ℂ}

/-- In the integrable case use invariance of the integral. For nonintegrable
functions the Bochner integral in Mathlib is zero by definition. -/
theorem integral_eq_zero_of_central_phase [MeasurableSpace X] {π : Measure X}
    (hs : MeasurePreserving s π π) (ha : a ≠ 1) (he : ∀ x, Φ (s x) = a * Φ x) :
    (∫ x, Φ x ∂π) = 0 := by
  by_cases hi : Integrable Φ π
  · have hm : AEStronglyMeasurable Φ (π.map s) := hs.map_eq.symm ▸ hi.aestronglyMeasurable
    have h : (∫ x, Φ x ∂π) = a * ∫ x, Φ x ∂π := by
      calc
        _ = ∫ x, Φ (s x) ∂π := by rw [← integral_map hs.measurable.aemeasurable hm, hs.map_eq]
        _ = _ := by simp_rw [he, integral_const_mul]
    have hz : (a - 1) * (∫ x, Φ x ∂π) = 0 := by rw [sub_mul, one_mul, ← h, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ha)
  · exact integral_undef hi

theorem norm_sq_invariant_of_central_phase (ha : ‖a‖ = 1)
    (he : ∀ x, Φ (s x) = a * Φ x) (x : X) : ‖Φ (s x)‖ ^ 2 = ‖Φ x‖ ^ 2 := by
  rw [he, norm_mul, ha, one_mul]

/-- One nontrivial eigenvalue suffices for the mean, while invariance
of the square holds under every transformation in the family. -/
theorem central_mean_and_square [MeasurableSpace X] {π : Measure X}
    (hA : ∀ g, MeasurePreserving (A g) π π) (hχ : ∀ g, ‖χ g‖ = 1)
    (hne : ∃ g, χ g ≠ 1) (he : ∀ g x, Φ (A g x) = χ g * Φ x) :
    (∫ x, Φ x ∂π) = 0 ∧ ∀ g x, ‖Φ (A g x)‖ ^ 2 = ‖Φ x‖ ^ 2 := by
  obtain ⟨g,hg⟩ := hne
  exact ⟨integral_eq_zero_of_central_phase (hA g) hg (he g),
    fun u => norm_sq_invariant_of_central_phase (hχ u) (he u)⟩

theorem continuous_central_square [TopologicalSpace X] (hΦ : Continuous Φ)
    (hχ : ∀ g, ‖χ g‖ = 1) (he : ∀ g x, Φ (A g x) = χ g * Φ x) :
    Continuous (fun x => ‖Φ x‖ ^ 2) ∧ ∀ g x, ‖Φ (A g x)‖ ^ 2 = ‖Φ x‖ ^ 2 :=
  ⟨hΦ.norm.pow 2, fun g => norm_sq_invariant_of_central_phase (hχ g) (he g)⟩

theorem continuous_cylinder_square [TopologicalSpace Y] {Ω : Set Y} {φ : Y → ℂ}
    (hΩ : IsClopen Ω) (hφ : Continuous φ) :
    Continuous (Ω.indicator (fun y => ‖φ y‖ ^ 2)) :=
  hΩ.continuous_indicator (hφ.norm.pow 2)

/-- A cylinder indicator and a finite-coordinate test use only the union
of their original coordinate sets. -/
theorem dependsOn_cylinder_square {ι : Type*} [DecidableEq ι] {Z : ι → Type*}
    {Ω : Set (∀ i, Z i)} {φ : (∀ i, Z i) → ℂ} {S B : Finset ι}
    (hΩ : DependsOn (fun y => y ∈ Ω) (↑S : Set ι)) (hφ : DependsOn φ (↑B : Set ι)) :
    DependsOn (Ω.indicator (fun y => ‖φ y‖ ^ 2)) (↑(S ∪ B) : Set ι) := by
  intro x y h
  have he : x ∈ Ω ↔ y ∈ Ω :=
    Iff.of_eq (hΩ (fun i hi => h i (Finset.mem_union_left _ hi)))
  have hp : φ x = φ y := hφ (fun i hi => h i (Finset.mem_union_right _ hi))
  by_cases hx : x ∈ Ω
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (he.mp hx), hp]
  · rw [Set.indicator_of_not_mem hx, Set.indicator_of_not_mem (mt he.mpr hx)]

end Manin
