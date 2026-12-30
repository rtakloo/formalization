import Manin.ConeControl
import Manin.Endpoints
import Manin.SectionFour
import Manin.Closure
import Manin.Smoothing

/-! Common part of the argument on pp. 29–32. No choice of arithmetic
realization or equality of the Brauer set and the closure is built in. -/

namespace Manin

open MeasureTheory Set Filter Asymptotics

variable {P A E K : Type*} [MeasurableSpace A] [MeasurableSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace (E →L[ℝ] ℝ)]
    {D : CountingData P A (E →L[ℝ] ℝ)} {a : E}
    {μ : Measure K} {h : K → P → (E →L[ℝ] ℝ)} {R : ℝ}

/-- Uniform motion of the vector height controls the exponential factor
in Lemma 4.2, by evaluation at the anticanonical class. -/
theorem variation_of_logHeightPairing (hh : LogHeightPairing D a)
    (hu : ∀ᵐ k ∂μ, ∀ x, ‖h k x - D.multiheight x‖ ≤ R) :
    ∀ᵐ k ∂μ, ∀ x, ‖h k x - D.multiheight x‖ ≤ R ∧
      h k x a ≤ Real.log (D.height x) + R * ‖a‖ := by
  filter_upwards [hu] with k hk
  intro x
  refine ⟨hk x, ?_⟩
  rw [← hh x, add_comm, ← sub_le_iff_le_add]
  exact (le_abs_self _).trans (((h k x - D.multiheight x).le_opNorm a).trans
    (mul_le_mul_of_nonneg_right (hk x) (norm_nonneg a)))

variable [FiniteDimensional ℝ E] [TopologicalSpace A] [CompactSpace A]
    {C : Set E} {box : (E →L[ℝ] ℝ) → Set (E →L[ℝ] ℝ)} {r : ℝ}

/-- Deduce the continuous test limit for the supplied measure from localized
convergence, cone and height data, a strip cover and smoothed upper bounds. -/
theorem formula5_of_comparison [IsProbabilityMeasure μ]
    (hl : LocalizedMeasures D) (ha : a ∈ interior C) (hs : TranslatedConeSupport D C)
    (hh : LogHeightPairing D a) (hσ : SliceSupport D C a) (hc : SlabCover D box)
    (hb : ∀ t, ∀ v ∈ box t, ‖v - t‖ ≤ r)
    (hu : ∀ᵐ k ∂μ, ∀ x, ‖h k x - D.multiheight x‖ ≤ R)
    (hm : SmoothedBound μ h (fun t => t a)) : Formula5 D := by
  have hbox : BoxMass D box := boxMass_of_smoothedBound hb
    (variation_of_logHeightPairing hh hu) hm
  exact formula5_of_intervalTests_and_boxes (intervalTests_of_localizedMeasures hl)
    (compactControl_of_translatedCone ha hs hh hσ) hbox hc

end Manin
