import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Bounded

/-! Section 6. Tests supported on the open local orbits at finitely many places.
Their zero extensions may be discontinuous only on a closed null set. -/

namespace Manin

open MeasureTheory Set
open scoped Classical NNReal

variable {ι : Type*} {Y : ι → Type*} {s : Finset ι} {U : ∀ v, Set (Y v)}
    {φ : (∀ v, Y v) → ℂ} {f : ∀ v, U v → ℂ}

noncomputable def nilLocalBad (s : Finset ι) (U : ∀ v, Set (Y v)) : Set (∀ v, Y v) :=
  {y | ∃ v ∈ s, y v ∉ U v}

noncomputable def nilZeroExtend {X : Type*} {A : Set X} (g : A → ℂ) (x : X) : ℂ :=
  if h : x ∈ A then g ⟨x,h⟩ else 0

noncomputable def nilLocalTest (s : Finset ι) (φ : (∀ v, Y v) → ℂ)
    (f : ∀ v, U v → ℂ) (y : ∀ v, Y v) : ℂ :=
  φ y * ∏ v ∈ s, nilZeroExtend (f v) (y v)

theorem nilLocalBad_eq (s : Finset ι) (U : ∀ v, Set (Y v)) :
    nilLocalBad s U = ((s : Set ι).pi U)ᶜ := by
  ext y
  simp [nilLocalBad, mem_pi]

variable [∀ v, TopologicalSpace (Y v)]

theorem isClosed_nilLocalBad (hU : ∀ v ∈ s, IsOpen (U v)) : IsClosed (nilLocalBad s U) := by
  rw [nilLocalBad_eq]
  exact (isOpen_set_pi s.finite_toSet hU).isClosed_compl

/-- The probability of the good cylinder is exactly one, including for an empty set
of places. No global measurability of every open in the product is necessary. -/
theorem measure_nilLocalBad [∀ v, MeasurableSpace (Y v)] [∀ v, OpensMeasurableSpace (Y v)]
    (m : ∀ v, Measure (Y v)) [∀ v, IsProbabilityMeasure (m v)] (M : ℝ≥0)
    (hU : ∀ v ∈ s, IsOpen (U v)) (hnull : ∀ v ∈ s, m v (U v)ᶜ = 0) :
    (M • Measure.infinitePi m) (nilLocalBad s U) = 0 := by
  have hm : ∀ v ∈ s, MeasurableSet (U v) := fun v hv => (hU v hv).measurableSet
  have hp : Measure.infinitePi m ((s : Set ι).pi U) = 1 := by
    rw [Measure.infinitePi_pi m hm]
    exact Finset.prod_eq_one fun v hv => (measure_of_measure_compl_eq_zero (hnull v hv)).trans
      measure_univ
  have hmeas : MeasurableSet ((s : Set ι).pi U) := MeasurableSet.pi s.finite_toSet.countable hm
  rw [Measure.coe_nnreal_smul_apply, nilLocalBad_eq, measure_compl hmeas (measure_ne_top _ _),
    hp, measure_univ, tsub_self, mul_zero]

theorem continuousOn_nilLocalTest (hφ : Continuous φ) (hf : ∀ v ∈ s, IsLocallyConstant (f v)) :
    ContinuousOn (nilLocalTest s φ f) (nilLocalBad s U)ᶜ := by
  unfold nilLocalTest
  refine hφ.continuousOn.mul (continuousOn_finset_prod
    (f := fun v (y : ∀ i, Y i) => nilZeroExtend (f v) (y v)) s ?_)
  intro v hv
  have hcont : ContinuousOn (nilZeroExtend (f v)) (U v) := by
    rw [continuousOn_iff_continuous_restrict]
    have heq : (U v).restrict (nilZeroExtend (f v)) = f v := by
      ext x
      simp [Set.restrict, nilZeroExtend, x.property]
    rw [heq]
    exact (hf v hv).continuous
  refine hcont.comp (continuous_apply v).continuousOn ?_
  intro y hy
  by_contra h
  exact hy ⟨v, hv, h⟩

theorem bounded_nilLocalTest [∀ v, CompactSpace (Y v)] (hφ : Continuous φ)
    (hb : ∀ v ∈ s, ∃ C : ℝ, ∀ x, ‖f v x‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖nilLocalTest s φ f y‖ ≤ C := by
  choose! B hB using hb
  obtain ⟨P, hP⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  refine ⟨|P| * ∏ v ∈ s, |B v|, mul_nonneg (abs_nonneg _)
    (Finset.prod_nonneg fun _ _ => abs_nonneg _), fun y => ?_⟩
  rw [nilLocalTest, norm_mul]
  refine mul_le_mul ((hP y (mem_univ _)).trans (le_abs_self _))
    ((Finset.norm_prod_le _ _).trans (Finset.prod_le_prod (fun _ _ => norm_nonneg _) ?_))
    (norm_nonneg _) (abs_nonneg _)
  intro v hv
  by_cases h : y v ∈ U v
  · rw [nilZeroExtend, dif_pos h]
    exact (hB v hv _).trans (le_abs_self _)
  · rw [nilZeroExtend, dif_neg h, norm_zero]
    exact abs_nonneg _

end Manin
