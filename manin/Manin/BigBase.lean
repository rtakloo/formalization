import Manin.BigCompare
import Manin.BigWeight

/-! §10, final local calculation. The input estimate is on the full
anticanonical measure with the gain factor. Disintegration supplies the
estimate on each integral fiber, with its actual negative height power.
The integral subgroup in the fiber has mass one for that same measure. -/
namespace Manin

open MeasureTheory Set Filter Asymptotics
open scoped ENNReal

variable {J : Type*} [Fintype J] [Nonempty J] (ℓ κ : J → ℝ)

noncomputable def bigBaseWeight {X : Type*} [MeasurableSpace X]
    (dm : Measure X) (u : X → J → ℝ) : Measure X :=
  bumpMeasure dm (fun x => (Real.exp (∑ j, ℓ j * u x j)) ^ (-bigA ℓ κ))

theorem big_base_density {X : Type*} [MeasurableSpace X]
    (dm : Measure X) (u : X → J → ℝ) :
    bigBaseWeight ℓ κ dm u = dm.withDensity (fun x => bigHeightDensity ℓ κ (u x)) := by
  unfold bigBaseWeight bumpMeasure
  congr 1
  funext x
  dsimp only
  rw [bigHeightDensity,← Real.exp_mul,mul_comm _ (-bigA ℓ κ)]

theorem big_base_weighted {X : Type*} [MeasurableSpace X]
    {dg η : Measure X} {u : X → J → ℝ} (hu : Measurable u)
    (hη : η = bumpMeasure dg (fun x => Real.exp (-(∑ j, κ j * u x j)))) :
    bigWeighted ℓ κ η u = dg.withDensity (fun x => bigHeightDensity ℓ κ (u x)) := by
  rw [hη,big_weighted_height ℓ κ u dg hu]
  exact big_base_density ℓ κ dg u

section Rectangle
variable {N : Type*} [Group N] {M K : Subgroup N} {U : Set (BigQuotient M)}
    (σ : BigQuotient M → N) (hs : Function.RightInverse σ (bigProjection M))
    (hK : ∀ g ∈ K, bigProjection M g ∈ U) (hσ : ∀ z ∈ U, σ z ∈ K)

include hK hσ

theorem big_base_rectangle :
    (bigProduct σ hs) ⁻¹' (K : Set N) = {x : M | (x : N) ∈ K} ×ˢ U := by
  ext ⟨x,z⟩
  change (x : N) * σ z ∈ K ↔ (x : N) ∈ K ∧ z ∈ U
  constructor
  · intro hx
    have hz := hK _ hx
    rw [big_projection_mul,hs z] at hz
    exact ⟨by simpa only [mul_inv_cancel_right] using
      K.mul_mem hx (K.inv_mem (hσ z hz)),hz⟩
  · exact fun h => K.mul_mem h.1 (hσ z h.2)

theorem big_base_reference [MeasurableSpace N] [MeasurableSpace (BigQuotient M)]
    {dm : Measure M} {dy : Measure (BigQuotient M)} [SFinite dy] {dg : Measure N}
    (he : Measurable (bigProduct σ hs)) (hg : (dm.prod dy).map (bigProduct σ hs) = dg)
    (hu : dy U = 1) (hk : MeasurableSet (K : Set N)) (hm : dg K = 1)
    {y : BigQuotient M} (hy : y ∈ U) {u : N → J → ℝ} (h0 : ∀ g ∈ K, u g = 0) :
    bigBaseWeight ℓ κ dm (fun x : M => u ((x : N) * σ y)) {x : M | (x : N) ∈ K} = 1 := by
  let L := {x : M | (x : N) ∈ K}
  have hL : MeasurableSet L := measurable_subtype_coe hk
  have hmass : dm L = 1 := by
    rw [← hg,Measure.map_apply he hk,big_base_rectangle σ hs hK hσ,Measure.prod_prod,
      hu,mul_one] at hm
    exact hm
  rw [big_base_density,withDensity_apply _ hL]
  calc
    _ = ∫⁻ _ in L, (1 : ℝ≥0∞) ∂dm := by
      refine lintegral_congr_ae ((ae_restrict_mem hL).mono fun x hx => ?_)
      simp [bigHeightDensity,h0 _ (K.mul_mem hx (hσ y hy))]
    _ = 1 := by rw [setLIntegral_const,hmass,mul_one]

end Rectangle

/-- Local data on one good place. The measure η is the anticanonical
measure on the open orbit in the normalization fixed by dg. -/
structure BigIntegralBase {N : Type*} [Group N] [MeasurableSpace N] (M : Subgroup N)
    [MeasurableSpace (BigQuotient M)] where
  σ : BigQuotient M → N
  sectionLaw : Function.RightInverse σ (bigProjection M)
  dm : Measure M
  dy : Measure (BigQuotient M)
  sf : SFinite dy
  dg : Measure N
  sectionMeas : Measurable (bigProduct σ sectionLaw)
  law : (dm.prod dy).map (bigProduct σ sectionLaw) = dg
  projectionMeas : Measurable (bigProjection M)
  U : Set (BigQuotient M)
  baseMeas : MeasurableSet U
  baseMass : dy U = 1
  y : BigQuotient M
  integral : y ∈ U
  K : Subgroup N
  cellMeas : MeasurableSet (K : Set N)
  cellMass : dg K = 1
  base : ∀ g ∈ K, bigProjection M g ∈ U
  sectionCell : ∀ z ∈ U, σ z ∈ K
  u : N → J → ℝ
  meas : Measurable u
  nonneg : ∀ g, 0 ≤ u g
  zero : ∀ g ∈ K, u g = 0
  invariant : ∀ g k, k ∈ K → u (g*k) = u g
  η : Measure N
  finite : IsFiniteMeasure η
  form : η = bumpMeasure dg (fun g => Real.exp (-(∑ j, κ j * u g j)))

section Place
variable {N : Type*} [Group N] [MeasurableSpace N] {M : Subgroup N}
    [MeasurableSpace (BigQuotient M)] (d : BigIntegralBase κ M)

noncomputable def bigFiberVector (x : M) : J → ℝ := d.u ((x : N) * d.σ d.y)

theorem big_base_map :
    (bigBaseWeight ℓ κ d.dm (bigFiberVector κ d)).map
      (fun x => bigHeightProjection ℓ κ (bigFiberVector κ d x)) =
    ((bigWeighted ℓ κ d.η d.u).restrict (bigProjection M ⁻¹' d.U)).map
      (fun g => bigHeightProjection ℓ κ (d.u g)) := by
  letI := d.sf
  rw [big_base_weighted ℓ κ d.meas d.form,big_base_density]
  exact big_height_disintegrate ℓ κ d.σ d.sectionLaw d.sectionMeas d.law
    d.projectionMeas d.baseMeas d.baseMass d.integral d.sectionCell d.meas d.invariant

omit [Nonempty J] in
theorem measurable_bigFiberVector : Measurable (bigFiberVector κ d) :=
  d.meas.comp (d.sectionMeas.comp (measurable_id.prodMk (measurable_const (a := d.y))))

theorem big_fiber_reference :
    bigBaseWeight ℓ κ d.dm (bigFiberVector κ d) {x : M | (x : N) ∈ d.K} = 1 := by
  letI := d.sf
  exact big_base_reference ℓ κ d.σ d.sectionLaw d.base d.sectionCell d.sectionMeas
    d.law d.baseMass d.cellMeas d.cellMass d.integral d.zero

end Place

theorem big_base_estimate [DecidableEq J]
    {N : ℕ → Type} [∀ i, Group (N i)] [∀ i, MeasurableSpace (N i)]
    {M : ∀ i, Subgroup (N i)} [∀ i, MeasurableSpace (BigQuotient (M i))]
    (d : ∀ i, BigIntegralBase κ (M i)) {q : ℕ → ℝ} {ε : ℝ}
    {r : ↥(bigCritical ℓ κ) → PrimeRow} (hℓ : ∀ j, 0 < ℓ j)
    (hb : (fun i => (bigWeighted ℓ κ (d i).η (d i).u).real
      (bigProjection (M i) ⁻¹' (d i).U)ᶜ) =O[atTop] (fun i => q i ^ (-(1+ε))))
    (he : LocalEstimate q ε r (fun i => bigWeighted ℓ κ (d i).η (d i).u)
      (fun i g => bigHeightProjection ℓ κ ((d i).u g)) (fun _ _ => 1)) :
    LocalEstimate q ε r (fun i => bigBaseWeight ℓ κ (d i).dm (bigFiberVector κ (d i)))
      (fun i x => bigHeightProjection ℓ κ (bigFiberVector κ (d i) x)) (fun _ _ => 1) ∧
    (∀ i, IsFiniteMeasure (bigBaseWeight ℓ κ (d i).dm (bigFiberVector κ (d i)))) ∧
    (∀ i, bigBaseWeight ℓ κ (d i).dm (bigFiberVector κ (d i))
      {x : M i | (x : N i) ∈ (d i).K} = 1) := by
  haveI hη : ∀ i, IsFiniteMeasure (d i).η := fun i => (d i).finite
  haveI hw : ∀ i, IsFiniteMeasure (bigWeighted ℓ κ (d i).η (d i).u) :=
    fun i => big_weighted_finite ℓ κ (d i).η (d i).u hℓ (d i).nonneg
  have hu (i : ℕ) : Measurable (fun x => bigHeightProjection ℓ κ (bigFiberVector κ (d i) x)) :=
    (bigHeightProjection ℓ κ).continuous.measurable.comp (measurable_bigFiberVector κ (d i))
  have hv (i : ℕ) : Measurable (fun g => bigHeightProjection ℓ κ ((d i).u g)) :=
    (bigHeightProjection ℓ κ).continuous.measurable.comp (d i).meas
  refine ⟨?_,fun i => big_compare_finite (hu i) (hv i) (big_base_map ℓ κ (d i)),
    fun i => big_fiber_reference ℓ κ (d i)⟩
  exact big_local_estimate hu hv (fun i => (d i).projectionMeas (d i).baseMeas)
    (fun i => big_base_map ℓ κ (d i)) hb he

end Manin
