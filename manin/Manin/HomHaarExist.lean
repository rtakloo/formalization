import Manin.HomHaarUnique
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! Existence and uniqueness of the normalized kernel measure. The
stabilizer is locally compact and second countable, and its logarithm is
continuous. Only right invariance is assumed of its Haar measure. The
section of the logarithm need only be measurable. -/

namespace Manin
open MeasureTheory
open scoped ENNReal

variable {H A : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    [AddCommGroup A] [TopologicalSpace A] [T1Space A] [MeasurableSpace A] [BorelSpace A]
    [MeasurableAdd A] (L : H →* Multiplicative A) {t : A → H}

/-- Step B2: for fixed da and right Haar measure on the stabilizer there
is exactly one right-invariant kernel measure dk, finite on compact sets,
for which the right Haar measure is da × dk. -/
theorem hom_haar_kernel_exists_unique (hL : Continuous fun h => (L h).toAdd)
    (ht : Measurable t) (hLt : ∀ r, (L (t r)).toAdd = r) (da : Measure A) [SigmaFinite da]
    [da.IsAddRightInvariant] (ha : da ≠ 0) (muH : Measure H) [IsFiniteMeasureOnCompacts muH]
    [muH.IsMulRightInvariant] (hH : muH ≠ 0) :
    ∃! muK : Measure L.ker, IsFiniteMeasureOnCompacts muK ∧ muK.IsMulRightInvariant ∧
      muH = homHaarMeasure L da muK t := by
  have hcl : IsClosed (L.ker : Set H) := by
    have h : (L.ker : Set H) = (fun h => (L h).toAdd) ⁻¹' {0} := by
      ext h
      exact MonoidHom.mem_ker.trans toAdd_eq_zero.symm
    rw [h]
    exact isClosed_singleton.preimage hL
  haveI : LocallyCompactSpace L.ker := hcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  haveI : BorelSpace L.ker := Subtype.borelSpace (L.ker : Set H)
  haveI : SecondCountableTopology L.ker :=
    TopologicalSpace.Subtype.secondCountableTopology (L.ker : Set H)
  have hsf : ∀ μ : Measure L.ker, IsFiniteMeasureOnCompacts μ → SigmaFinite μ := by
    intro μ hμ
    infer_instance
  obtain ⟨μ₀, hfin, hright, hμ₀⟩ : ∃ μ₀ : Measure L.ker, IsFiniteMeasureOnCompacts μ₀ ∧
      μ₀.IsMulRightInvariant ∧ μ₀ ≠ 0 := by
    refine ⟨(Measure.haar : Measure L.ker).inv, inferInstance, inferInstance, fun h => ?_⟩
    have h1 : (Measure.haar : Measure L.ker).inv.inv = Measure.haar := Measure.inv_inv _
    rw [h, Measure.inv, Measure.map_zero] at h1
    exact NeZero.ne (Measure.haar : Measure L.ker) h1.symm
  haveI := hsf μ₀ hfin
  obtain ⟨c, _, hc, h⟩ := hom_haar_normalize L hL.measurable ht hLt da ha muH hH μ₀ hμ₀
  refine ⟨c • μ₀, ⟨⟨fun C hC => ?_⟩, inferInstance, h⟩, ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hc.lt_top hC.measure_lt_top
  · rintro μ ⟨hμ, _, hμH⟩
    haveI := hsf μ hμ
    exact hom_haar_kernel_unique L hL.measurable ht hLt da ha (hμH.symm.trans h)

end Manin
