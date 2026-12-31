import Manin.BigTube
import Manin.BigProjection
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! §10. At an integral base point the measure on the complete vector of
local heights is independent of the base coordinate. Weighting and then
projecting the vector therefore agrees with disintegration over the
integral part of the base, whose mass is one. -/
namespace Manin

open MeasureTheory Set
open scoped ENNReal

section
variable {X Y G Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace G] [MeasurableSpace Z] [MeasurableSpace W]

theorem big_reweight_map (μ : Measure X) {u : X → Z} (hu : Measurable u)
    {w : Z → ℝ≥0∞} (hw : Measurable w) :
    (μ.withDensity (fun x => w (u x))).map u = (μ.map u).withDensity w := by
  ext s hs
  rw [Measure.map_apply hu hs,withDensity_apply _ (hu hs),withDensity_apply _ hs,
    setLIntegral_map hs hw hu]

variable {μ : Measure X} {ν : Measure Y} [SFinite ν] {ω : Measure G}
    {e : X × Y → G} {π : G → Y} {U : Set Y} {y : Y} {h : G → Z}
    (he : Measurable e) (hω : (μ.prod ν).map e = ω)
    (hπ : Measurable π) (hp : ∀ x z, π (e (x,z)) = z)
    (hU : MeasurableSet U) (hu : ν U = 1) (hy : y ∈ U)
    (hh : Measurable h) (hi : ∀ x z, z ∈ U → h (e (x,z)) = h (e (x,y)))

include he hω hπ hp hU hu hy hh hi

theorem big_vector_disintegrate :
    μ.map (fun x => h (e (x,y))) = (ω.restrict (π ⁻¹' U)).map h := by
  have hm : Measurable (fun x => h (e (x,y))) :=
    hh.comp (he.comp (measurable_id.prodMk measurable_const))
  ext s hs
  rw [Measure.map_apply hm hs,Measure.map_apply hh hs,Measure.restrict_apply (hh hs)]
  let D := h ⁻¹' s ∩ π ⁻¹' U
  have hd : MeasurableSet D := (hh hs).inter (hπ hU)
  have hr : e ⁻¹' D = bigSlice e D y ×ˢ U := by
    apply big_tube_rect hy
    · intro x z hx
      exact hp x z ▸ (show π (e (x,z)) ∈ U from hx.2)
    · intro x z t hz ht
      simp only [D,mem_inter_iff,mem_preimage,hp,hi x z hz,hi x t ht,hz,ht]
  have heq : bigSlice e D y = (fun x => h (e (x,y))) ⁻¹' s := by
    ext x
    simp [bigSlice,D,hp,hy]
  exact (congrArg μ heq.symm).trans (big_tube_mass he hω hu hd hr).symm

theorem big_weighted_projection {w : Z → ℝ≥0∞} (hw : Measurable w)
    {p : Z → W} (hp' : Measurable p) :
    (μ.withDensity (fun x => w (h (e (x,y))))).map (fun x => p (h (e (x,y)))) =
      ((ω.withDensity (fun g => w (h g))).restrict (π ⁻¹' U)).map (fun g => p (h g)) := by
  have hm : Measurable (fun x => h (e (x,y))) :=
    hh.comp (he.comp (measurable_id.prodMk measurable_const))
  change (μ.withDensity (fun x => w (h (e (x,y))))).map (p ∘ fun x => h (e (x,y))) =
    ((ω.withDensity (fun g => w (h g))).restrict (π ⁻¹' U)).map (p ∘ h)
  rw [restrict_withDensity (hπ hU),← Measure.map_map hp' hm,← Measure.map_map hp' hh,
    big_reweight_map _ hm hw,big_reweight_map _ hh hw,
    big_vector_disintegrate he hω hπ hp hU hu hy hh hi]

end

variable {J : Type*} [Fintype J] [Nonempty J] (ℓ κ : J → ℝ)

noncomputable def bigHeightDensity (t : J → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-bigA ℓ κ * ∑ j, ℓ j * t j))

theorem measurable_bigHeightDensity : Measurable (bigHeightDensity ℓ κ) := by
  have hc : Continuous (fun t : J → ℝ => ∑ j, ℓ j * t j) :=
    continuous_finset_sum _ (fun j _ => continuous_const.mul (continuous_apply j))
  exact (continuous_const.mul hc).rexp.measurable.ennreal_ofReal

/-- Use the right translate relating two fibers. The quotient by M need
not carry a group law. -/
theorem big_height_disintegrate {N : Type*} [Group N] [MeasurableSpace N] {M : Subgroup N}
    [MeasurableSpace (BigQuotient M)] (σ : BigQuotient M → N)
    (hs : Function.RightInverse σ (bigProjection M))
    {μ : Measure M} {ν : Measure (BigQuotient M)} [SFinite ν] {ω : Measure N}
    (he : Measurable (bigProduct σ hs)) (hω : (μ.prod ν).map (bigProduct σ hs) = ω)
    (hπ : Measurable (bigProjection M)) {U : Set (BigQuotient M)}
    (hU : MeasurableSet U) (hu : ν U = 1) {y : BigQuotient M} (hy : y ∈ U)
    {K : Subgroup N} (hσ : ∀ z ∈ U, σ z ∈ K)
    {h : N → J → ℝ} (hh : Measurable h) (hi : ∀ g k, k ∈ K → h (g*k) = h g) :
    (μ.withDensity (fun x : M => bigHeightDensity ℓ κ (h ((x : N) * σ y)))).map
        (fun x : M => bigHeightProjection ℓ κ (h ((x : N) * σ y))) =
      ((ω.withDensity (fun g => bigHeightDensity ℓ κ (h g))).restrict
        (bigProjection M ⁻¹' U)).map (fun g => bigHeightProjection ℓ κ (h g)) := by
  refine big_weighted_projection he hω hπ ?_ hU hu hy hh ?_
    (measurable_bigHeightDensity ℓ κ) (bigHeightProjection ℓ κ).continuous.measurable
  · exact fun x z => (big_projection_mul M x (σ z)).trans (hs z)
  · intro x z hz
    change h ((x : N) * σ z) = h ((x : N) * σ y)
    rw [big_fiber_translate σ x y z]
    exact hi _ _ (K.mul_mem (K.inv_mem (hσ y hy)) (hσ z hz))

end Manin
