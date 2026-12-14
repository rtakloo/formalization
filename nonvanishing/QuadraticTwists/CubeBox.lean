import QuadraticTwists.TestApprox
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Interval boxes in the compact cube of local eigenvalues -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Transfer
open MeasureTheory

abbrev Segment := ↥(Set.Icc (-2:ℝ) 2)

/-- Only the extremes of the closure can belong to the frontier. The argument
works in the relative topology and includes empty and one-point intervals. -/
theorem interval_finite_frontier {X : Type*} [LinearOrder X] [TopologicalSpace X]
    [OrderClosedTopology X] {s : Set X} (hs : Set.OrdConnected s) :
    (frontier s).Finite := by
  refine (closure s).finite_diff_iUnion_Ioo.subset ?_
  rintro x ⟨hx, hn⟩
  refine ⟨hx, ?_⟩
  intro h
  simp only [Set.mem_iUnion] at h
  obtain ⟨a, ha, b, hb, hax, hxb⟩ := h
  obtain ⟨c, hcx, hc⟩ := mem_closure_iff.mp ha (Set.Iio x) isOpen_Iio hax
  obtain ⟨d, hxd, hd⟩ := mem_closure_iff.mp hb (Set.Ioi x) isOpen_Ioi hxb
  exact hn (interior_maximal (Set.Ioo_subset_Icc_self.trans (hs.out hc hd))
    isOpen_Ioo ⟨hcx, hxd⟩)

theorem box_measurable (P : Finset ℕ) (I : ↥P → Set Segment)
    (hi : ∀ p, Set.OrdConnected (I p)) : MeasurableSet (Set.pi Set.univ I) :=
  MeasurableSet.univ_pi fun p => (hi p).measurableSet

/-- A boundary point must lie over the boundary of some coordinate interval. -/
theorem box_frontier (μ : Measure Segment) [IsProbabilityMeasure μ] [NoAtoms μ]
    (P : Finset ℕ) (I : ↥P → Set Segment) (hi : ∀ p, Set.OrdConnected (I p)) :
    Measure.pi (fun _ : ↥P => μ) (frontier (Set.pi Set.univ I)) = 0 := by
  refine measure_mono_null (t := ⋃ p : ↥P, (fun x : Cube P => x p) ⁻¹' frontier (I p))
    ?_ (measure_iUnion_null fun p =>
      Measure.pi_eval_preimage_null (fun _ : ↥P => μ) (i := p)
        ((interval_finite_frontier (hi p)).measure_zero μ))
  rintro x ⟨hx, hn⟩
  rw [interior_pi_set (Set.finite_univ)] at hn
  by_contra h
  apply hn
  intro p hp
  by_contra hxi
  exact h (Set.mem_iUnion.mpr ⟨p, mem_closure_pi.mp hx p hp, hxi⟩)

theorem box_positive (μ : Measure Segment) [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    (P : Finset ℕ) (I : ↥P → Set Segment) (h : ∀ p, (interior (I p)).Nonempty) :
    0 < Measure.pi (fun _ : ↥P => μ) (interior (Set.pi Set.univ I)) := by
  apply isOpen_interior.measure_pos (Measure.pi (fun _ : ↥P => μ))
  rw [interior_pi_set Set.finite_univ]
  exact Set.univ_pi_nonempty_iff.mpr h

end QuadraticTwists.Arithmetic.Transfer
