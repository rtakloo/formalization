import Manin.PadicDisk
import Manin.PadicNumerator
import Manin.PadicPuncture
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Lemma 6.2 and the local measure of §2. The coordinate expression for
the metric measure on the open group only uses the punctured disk. -/
namespace Manin
open MeasureTheory Set
open scoped ENNReal

variable {p : ℕ} [Fact p.Prime] {Y D : Type*} [MeasurableSpace Y] [MeasurableSpace D]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] {μ : Measure D} {A : Set D}
    {ν : Measure Y} {σ : Measure ℤ_[p]} [SFinite σ] {c : Y × ℤ_[p] → D} {L : D → Y × ℤ_[p]}

theorem padic_punctured_frame {a : Y × ℤ_[p] → ℝ≥0∞}
    (ha : MeasurableSet A) (hc : Measurable c) (hl : Measurable L)
    (hi : ∀ q, q.2 ∈ padicPunctured p → c q ∈ A)
    (he : ∀ q, q.2 ∈ padicPunctured p → L (c q) = q)
    (hω : ((ν.prod (σ.restrict (padicPunctured p))).withDensity a).map c = μ.restrict A)
    (F : Y → ℤ_[p] → ℤ_[p]) (hF : ∀ y, PadicNumerator (F y))
    (h0 : ∀ y, PadicInt.toZMod (F y 0) ≠ 0)
    (hframe : ∀ q, q.2 ∈ padicPunctured p → a q = ENNReal.ofReal ‖F q.1 q.2‖) :
    PadicDisk μ A ν σ c L (padicPunctured p) := by
  refine ⟨padicOrderOne_subset_punctured p,ha,hc,hl,hi,he,?_⟩
  have hs : ∀ᵐ q ∂ν.prod (σ.restrict (padicPunctured p)), q.2 ∈ padicPunctured p := by
    apply (Measure.ae_prod_iff_ae_ae ((padicPunctured_measurable p).preimage measurable_snd)).mpr
    exact Filter.Eventually.of_forall fun _ => ae_restrict_mem (padicPunctured_measurable p)
  have hw : a =ᵐ[ν.prod (σ.restrict (padicPunctured p))] 1 := by
    filter_upwards [hs] with q hq
    have hu : IsUnit (F q.1 q.2) := by
      obtain ⟨w,hw⟩ := (padic_zero_iff_dvd q.2).mp hq.1
      rw [hw]
      exact padic_numerator_isUnit (hF q.1) (padic_unit_iff_residue.mpr (h0 q.1)) w
    change a q = 1
    rw [hframe q hq,PadicInt.isUnit_iff.mp hu,ENNReal.ofReal_one]
  rwa [withDensity_congr_ae hw,withDensity_one] at hω

end Manin
