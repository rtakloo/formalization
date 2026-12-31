import Manin.BigBase
import Manin.PeyreScale

/-! Theorem 10.1. Compute the projection of the normalized local
measure at all places, whether or not the base point is integral. -/
namespace Manin
open MeasureTheory Set
open scoped ENNReal

variable {X Y G : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace G]
    {dm : Measure X} {dy : Measure Y} [SFinite dm] [SFinite dy]
    {dg : Measure G} {e : X × Y → G} {p : G → Y} {w : G → ℝ≥0∞}

theorem big_weighted_base (he : Measurable e) (hg : (dm.prod dy).map e = dg)
    (hp : Measurable p) (h : ∀ x y, p (e (x,y)) = y) (hw : Measurable w) :
    (dg.withDensity w).map p =
      dy.withDensity (fun y => (dm.withDensity (fun x => w (e (x,y)))) univ) := by
  ext S hs
  have hr : e ⁻¹' (p ⁻¹' S) = univ ×ˢ S := by
    ext ⟨x,y⟩
    simp only [mem_preimage,h,mem_prod,mem_univ,true_and]
  rw [Measure.map_apply hp hs,withDensity_apply w (hp hs),← hg,
    setLIntegral_map (hp hs) hw he,hr,setLIntegral_prod_symm (fun z => w (e z)) (hw.comp he).aemeasurable,
    withDensity_apply _ hs]
  simp only [withDensity_apply _ MeasurableSet.univ]

theorem big_normalized_base (he : Measurable e) (hg : (dm.prod dy).map e = dg)
    (hp : Measurable p) (h : ∀ x y, p (e (x,y)) = y) (hw : Measurable w)
    {μ : Measure G} {ν : Y → Measure X}
    (hμ : μ = dg.withDensity w)
    (hν : ∀ y, ν y = dm.withDensity (fun x => w (e (x,y))))
    (hi : 0 < μ.real univ) [IsFiniteMeasure μ] [∀ y, IsFiniteMeasure (ν y)] :
    (peyreProbability μ).map p =
      dy.withDensity (fun y => ENNReal.ofReal ((ν y).real univ / μ.real univ)) := by
  have hmap : μ.map p = dy.withDensity (fun y => ν y univ) := by
    simp_rw [hμ,hν]
    exact big_weighted_base he hg hp h hw
  have hn : μ univ ≠ 0 := by
    intro hz
    simp [measureReal_def,hz] at hi
  rw [peyreProbability,ProbabilityTheory.cond,Measure.restrict_univ,Measure.map_smul,
    hmap,← withDensity_smul' _ _ (ENNReal.inv_ne_top.mpr hn)]
  congr 1
  funext y
  rw [Pi.smul_apply,smul_eq_mul,ENNReal.ofReal_div_of_pos hi,measureReal_def,measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_toReal (measure_ne_top _ _),
    div_eq_mul_inv,mul_comm]

theorem big_fiber_density {N : Type*} [Group N] [MeasurableSpace N] {M : Subgroup N}
    [MeasurableSpace (BigQuotient M)]
    {J : Type*} [Fintype J] [Nonempty J] (ℓ κ : J → ℝ)
    (σ : BigQuotient M → N) (hs : Function.RightInverse σ (bigProjection M))
    {dm : Measure M} {dy : Measure (BigQuotient M)} [SFinite dm] [SFinite dy]
    {dg : Measure N} {u : N → J → ℝ}
    (he : Measurable (bigProduct σ hs)) (hg : (dm.prod dy).map (bigProduct σ hs) = dg)
    (hp : Measurable (bigProjection M)) (hu : Measurable u)
    [IsFiniteMeasure (bigBaseWeight ℓ κ dg u)]
    [∀ y, IsFiniteMeasure (bigBaseWeight ℓ κ dm (fun x : M => u ((x : N) * σ y)))]
    (hi : 0 < (bigBaseWeight ℓ κ dg u).real univ) :
    (peyreProbability (bigBaseWeight ℓ κ dg u)).map (bigProjection M) =
      dy.withDensity (fun y => ENNReal.ofReal
        ((bigBaseWeight ℓ κ dm (fun x : M => u ((x : N) * σ y))).real univ /
          (bigBaseWeight ℓ κ dg u).real univ)) := by
  refine big_normalized_base (ν := fun y =>
    bigBaseWeight ℓ κ dm (fun x : M => u ((x : N) * σ y))) he hg hp ?_
    ((measurable_bigHeightDensity ℓ κ).comp hu) (big_base_density ℓ κ dg u)
    (fun _ => big_base_density ℓ κ dm _) hi
  intro x y
  change bigProjection M ((x : N) * σ y) = y
  rw [big_projection_mul,hs y]

end Manin
