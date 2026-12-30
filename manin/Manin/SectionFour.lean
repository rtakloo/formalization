import Manin.BoxTail
import Manin.SlabLimits

/-! §4, pp. 31–32. The same compact control and the same translated boxes
suffice for both estimates. The choice of adelic measure is still explicit
in the data. The closure argument follows this step in the paper. -/

namespace Manin

open Filter Asymptotics

variable {P A V : Type*} [MeasurableSpace A] [MeasurableSpace V] [SMul ℝ V]
  [TopologicalSpace V] {D : CountingData P A V}

theorem windowSupport_of_compactControl (hk : CompactControl D) : WindowSupport D := by
  obtain ⟨K, hK, _, hw⟩ := hk
  exact ⟨K, hK, hw⟩

variable [TopologicalSpace A] [CompactSpace A] [LocallyCompactSpace V] [T2Space V]
  {box : V → Set V}

/-- Combine the bounded interval and tail arguments for the specified measure.
The interval endpoint approximation after (4.8) belongs to the input hi. -/
theorem formula5_of_intervalTests_and_boxes (hi : IntervalTests D) (hk : CompactControl D)
    (hm : BoxMass D box) (hc : SlabCover D box) : Formula5 D :=
  formula5_of_truncation (slabLimits_of_intervalTests hi hk)
    (tailBound_of_boxes hm hc (windowSupport_of_compactControl hk))

/-- Conditional analytic count with the two truncation hypotheses discharged. -/
theorem count_asymptotic_of_intervalTests_and_boxes (hi : IntervalTests D)
    (hk : CompactControl D) (hm : BoxMass D box) (hc : SlabCover D box)
    (hTheta : 0 < D.alpha * D.beta * D.tau) :
    (fun B : ℝ => ((D.window B).card : ℝ)) ~[atTop]
      (fun B => D.alpha * D.beta * D.tau * scale D.b B) :=
  count_asymptotic_of_formula5 (formula5_of_intervalTests_and_boxes hi hk hm hc) hTheta

end Manin
