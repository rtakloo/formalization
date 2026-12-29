import HilbertBorelDomain
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.OpenPos

/-! §24. The volume on the left quotient is the pushforward of the
restriction to any fundamental domain. Inversion enters only the
quotient coordinates, not the Haar integral. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Set
open scoped Pointwise
variable {G : Type} [Group G] (Γ : Subgroup G)

theorem projection_saturation (U : Set G) :
    leftProjection Γ ⁻¹' (leftProjection Γ '' U) = ⋃ γ : Γ, γ • U := by
  ext x
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨γ,rfl⟩ := (leftProjection_fiber Γ x y).mp he.symm
    exact mem_iUnion.mpr ⟨γ,y,hy,rfl⟩
  intro hx
  obtain ⟨γ,y,hy,rfl⟩ := mem_iUnion.mp hx
  exact ⟨y,hy,(leftProjection_smul Γ γ y).symm⟩

variable [MeasurableSpace G]

def leftPush (μ : Measure G) (D : Set G) :=
  Measure.map (leftProjection Γ) (μ.restrict D)

theorem leftProjection_opens [TopologicalSpace G] [OpensMeasurableSpace G] :
    OpensMeasurableSpace (G ⧸ Γ) := by
  apply opensMeasurableSpace_iff_forall_measurableSet.mpr
  intro U hU
  exact (hU.preimage QuotientGroup.continuous_mk).measurableSet

variable [MeasurableInv G]

theorem leftProjection_measurable : Measurable (leftProjection Γ) :=
  QuotientGroup.measurable_coe.comp measurable_inv

theorem leftPush_preserving (μ : Measure G) (D : Set G) :
    MeasurePreserving (leftProjection Γ) (μ.restrict D) (leftPush Γ μ D) :=
  ⟨leftProjection_measurable Γ,rfl⟩

theorem leftPush_apply (μ : Measure G) (D : Set G) {B : Set (G ⧸ Γ)} (hB : MeasurableSet B) :
    leftPush Γ μ D B = μ (leftProjection Γ ⁻¹' B ∩ D) := by
  rw [leftPush,Measure.map_apply (leftProjection_measurable Γ) hB,
    Measure.restrict_apply (leftProjection_measurable Γ hB)]

variable {Γ} [Countable Γ] [MeasurableMul G] {μ : Measure G} [μ.IsMulLeftInvariant]
    {D D' : Set G}

theorem leftProjection_image {U : Set G} (hU : MeasurableSet U) :
    MeasurableSet (leftProjection Γ '' U) := by
  have h : MeasurableSet (leftProjection Γ ⁻¹' (leftProjection Γ '' U)) := by
    rw [projection_saturation]
    exact MeasurableSet.iUnion fun γ => by
      rw [show γ • U = (fun x => γ⁻¹ • x) ⁻¹' U by ext; exact mem_smul_set_iff_inv_smul_mem]
      exact measurable_const_smul _ hU
  change MeasurableSet ((QuotientGroup.mk : G → G ⧸ Γ) ⁻¹' (leftProjection Γ '' U))
  convert measurable_inv h using 1
  ext x
  simp only [mem_preimage,leftProjection,inv_inv]

theorem leftPush_independent (hd : IsFundamentalDomain Γ D μ) (hd' : IsFundamentalDomain Γ D' μ) :
    leftPush Γ μ D = leftPush Γ μ D' := by
  ext B hB
  rw [leftPush_apply _ _ _ hB,leftPush_apply _ _ _ hB]
  refine hd.measure_set_eq hd' (leftProjection_measurable Γ hB) ?_
  intro γ
  ext x
  simp only [mem_preimage,leftProjection_smul]

theorem leftPush_openPos [TopologicalSpace G] [IsTopologicalGroup G] [OpensMeasurableSpace G]
    [μ.IsOpenPosMeasure] (hd : IsFundamentalDomain Γ D μ) :
    (leftPush Γ μ D).IsOpenPosMeasure := by
  letI := leftProjection_opens Γ
  refine ⟨fun B hB hb => ?_⟩
  rw [leftPush_apply _ _ _ hB.measurableSet]
  intro hz
  apply (hB.preimage (leftProjection_cont Γ)).measure_ne_zero (μ:=μ)
    (hb.preimage (leftProjection_surj Γ))
  refine hd.measure_zero_of_invariant _ ?_ hz
  intro γ
  ext x
  simp only [mem_smul_set_iff_inv_smul_mem,mem_preimage,leftProjection_smul]

end QuadraticTwists.Hilbert.Hecke
