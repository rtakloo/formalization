import HilbertLeftVolume

/-! §24. Counting measure on the rational subgroup gives exactly
one copy of group volume on every injective chart. No finiteness
of the quotient volume is assumed. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Set
open scoped Pointwise
variable {G : Type} [Group G] {Γ : Subgroup G} {U D : Set G}

theorem leftProjection_disjoint (hi : InjOn (leftProjection Γ) U) :
    Pairwise (Function.onFun Disjoint (fun γ : Γ => γ • U ∩ D)) := by
  intro γ δ hne
  apply disjoint_left.mpr
  rintro x ⟨⟨a,ha,hax⟩,_⟩ ⟨⟨b,hb,hbx⟩,_⟩
  have he : γ • a = δ • b := hax.trans hbx.symm
  have hab : a = b := hi ha hb (by
    rw [← leftProjection_smul Γ γ a,he,leftProjection_smul])
  subst b
  exact hne (Subtype.ext (mul_right_cancel he))

variable [MeasurableSpace G] [MeasurableMul G] [MeasurableInv G]
    [Countable Γ] {μ : Measure G} [μ.IsMulLeftInvariant]

omit [μ.IsMulLeftInvariant] in
theorem leftPush_image (hU : MeasurableSet U) :
    leftPush Γ μ D (leftProjection Γ '' U) = μ (⋃ γ : Γ, γ • U ∩ D) := by
  rw [leftPush_apply _ _ _ (leftProjection_image hU),projection_saturation,iUnion_inter]

theorem leftPush_le (hd : IsFundamentalDomain Γ D μ) (hU : MeasurableSet U) :
    leftPush Γ μ D (leftProjection Γ '' U) ≤ μ U := by
  rw [leftPush_image hU,hd.measure_eq_tsum U]
  exact measure_iUnion_le _

theorem leftPush_chart (hd : IsFundamentalDomain Γ D μ) (hU : MeasurableSet U)
    (hi : InjOn (leftProjection Γ) U) :
    leftPush Γ μ D (leftProjection Γ '' U) = μ U := by
  rw [leftPush_image hU,hd.measure_eq_tsum U]
  exact measure_iUnion₀ ((leftProjection_disjoint hi).mono fun _ _ h => h.aedisjoint)
    (fun γ => (hU.nullMeasurableSet.smul γ).inter hd.nullMeasurableSet)

variable [TopologicalSpace G] [IsTopologicalGroup G] [OpensMeasurableSpace G]
    [IsLocallyFiniteMeasure μ]

theorem leftPush_local (hd : IsFundamentalDomain Γ D μ) :
    IsLocallyFiniteMeasure (leftPush Γ μ D) := by
  constructor
  intro y
  obtain ⟨x,rfl⟩ := leftProjection_surj Γ y
  obtain ⟨U,hx,ho,hf⟩ := μ.exists_isOpen_measure_lt_top x
  exact ⟨_,(leftProjection_open Γ U ho).mem_nhds (mem_image_of_mem _ hx),
    (leftPush_le hd ho.measurableSet).trans_lt hf⟩

theorem leftPush_finite (hd : IsFundamentalDomain Γ D μ) :
    IsFiniteMeasureOnCompacts (leftPush Γ μ D) := by
  letI := leftPush_local hd
  infer_instance

end QuadraticTwists.Hilbert.Hecke
