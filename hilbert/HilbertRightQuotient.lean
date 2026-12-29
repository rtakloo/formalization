import HilbertLeftDomain

/-! §24. Quotient coordinates are [x⁻¹], so right translation by g
acts by left multiplication by g⁻¹. Right invariance of the group
measure enters only after changing the fundamental domain. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Set
variable {G : Type} [Group G] (Γ : Subgroup G)

def quotientRight (g : G) (y : G ⧸ Γ) : G ⧸ Γ := g⁻¹ • y

theorem quotientRight_project (g x : G) :
    quotientRight Γ g (leftProjection Γ x) = leftProjection Γ (x*g) := by
  rw [leftProjection,leftProjection,mul_inv_rev]
  rfl

theorem quotientRight_apply (g h : G) (y : G ⧸ Γ) :
    quotientRight Γ h (quotientRight Γ g y) = quotientRight Γ (g*h) y := by
  simp only [quotientRight,mul_inv_rev,mul_smul]

theorem quotientRight_one (y : G ⧸ Γ) : quotientRight Γ 1 y = y := by
  simp [quotientRight]

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem quotientRight_joint :
    Continuous (fun z : G × (G ⧸ Γ) => quotientRight Γ z.1 z.2) :=
  continuous_fst.inv.smul continuous_snd

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [DiscreteTopology Γ]

theorem leftProjection_borel : BorelSpace (G ⧸ Γ) := by
  letI := leftProjection_opens Γ
  constructor
  refine le_antisymm ?_ OpensMeasurableSpace.borel_le
  intro B hB
  have hp := leftProjection_measurable Γ hB
  obtain ⟨U,ho,hi,hc⟩ := leftProjection_cover Γ
  let f (i : ℕ) := (leftProjection Γ) ∘ (Subtype.val : U i → G)
  have he (i : ℕ) : Topology.IsOpenEmbedding (f i) :=
    Topology.isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
      ⟨(leftProjection_cont Γ).comp continuous_subtype_val,
       fun x y h => Subtype.ext (hi i x.property y.property h),
       (leftProjection_open Γ).comp (ho i).isOpenMap_subtype_val⟩
  have hB' : B = ⋃ i, f i '' (f i ⁻¹' B) := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,rfl⟩ := leftProjection_surj Γ y
      obtain ⟨i,hx⟩ := hc x
      exact mem_iUnion.mpr ⟨i,⟨x,hx⟩,hy,rfl⟩
    intro hy
    obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hy
    exact hx
  rw [hB']
  letI : MeasurableSpace (G ⧸ Γ) := borel _
  letI : BorelSpace (G ⧸ Γ) := ⟨rfl⟩
  exact MeasurableSet.iUnion fun i => (he i).measurableEmbedding.measurableSet_image'
    (measurable_subtype_coe hp)

theorem quotientRight_measurable (g : G) : Measurable (quotientRight Γ g) := by
  letI := leftProjection_borel Γ
  exact ((quotientRight_joint Γ).comp (continuous_const.prodMk continuous_id)).measurable

theorem quotientRight_joint_measurable :
    Measurable (fun z : G × (G ⧸ Γ) => quotientRight Γ z.1 z.2) := by
  letI := leftProjection_borel Γ
  exact (quotientRight_joint Γ).measurable

variable (μ : Measure G)

theorem rightDomain_fundamental (g : G) :
    IsFundamentalDomain Γ ((fun x => x*g) ⁻¹' leftDomain Γ) μ := by
  refine IsFundamentalDomain.mk'
    ((leftDomain_measurable Γ).preimage (measurable_mul_const g)).nullMeasurableSet ?_
  intro x
  simpa only [mem_preimage,Subgroup.smul_def,smul_eq_mul,mul_assoc] using leftDomain_unique Γ (x*g)

variable [Countable Γ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

theorem quotientRight_preserving (g : G) :
    MeasurePreserving (quotientRight Γ g) (leftVolume Γ μ) (leftVolume Γ μ) := by
  refine ⟨quotientRight_measurable Γ g,?_⟩
  ext B hB
  rw [Measure.map_apply (quotientRight_measurable Γ g) hB]
  conv_lhs => rw [leftVolume_eq Γ μ (rightDomain_fundamental Γ μ g)]
  change leftPush Γ μ ((fun x => x*g) ⁻¹' leftDomain Γ) _ = leftPush Γ μ (leftDomain Γ) B
  rw [leftPush_apply _ _ _ (quotientRight_measurable Γ g hB),leftPush_apply _ _ _ hB]
  have hq : leftProjection Γ ⁻¹' (quotientRight Γ g ⁻¹' B) =
      (fun x => x*g) ⁻¹' (leftProjection Γ ⁻¹' B) := by
    ext x
    simp only [mem_preimage,quotientRight_project]
  rw [hq,← preimage_inter,measure_preimage_mul_right]

end QuadraticTwists.Hilbert.Hecke
