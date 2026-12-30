import Manin.CylinderAction
import Manin.FiniteIntegration
import Manin.ReferenceSets

/-! §3. Recover the finite cylinder formula from the projected
measures and the reference values of the local tests. -/

namespace Manin

open MeasureTheory Filter Set
open scoped BoundedContinuousFunction ENNReal

variable {Y : Type*} [MeasurableSpace Y] {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {p : ∀ i, Y → X i} {S : ∀ i, Set (X i)} {ν : Measure Y} {μ : ∀ i, Measure (X i)}
    {a : ℕ → ℝ}

/-- The finite marginal determines the mass of the entire cylinder. -/
theorem referenceCylinder_mass (hp : ∀ i, Measurable (p i)) (n : ℕ)
    (hmap : (ν.restrict (referenceCylinder p S n)).map (fun y (i : Fin n) => p i y) =
      ENNReal.ofReal (referenceTail a n) • Measure.pi (fun i : Fin n => μ i)) :
    ν (referenceCylinder p S n) = ENNReal.ofReal (referenceTail a n) *
      Measure.pi (fun i : Fin n => μ i) univ := by
  have he := congrArg (fun m => m univ) hmap
  have hq : Measurable (fun y (i : Fin n) => p i y) := measurable_pi_iff.mpr fun i => hp i
  dsimp only at he
  rwa [Measure.map_apply hq MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
    Measure.smul_apply, smul_eq_mul] at he

variable [∀ i, IsFiniteMeasure (μ i)] {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
    [MeasurableAdd₂ W] {u : ∀ i, X i → W} {χ : ∀ i, X i → ℂ}

/-- Project the restricted integral to the first n coordinates. The reference
conditions give the finite expressions for the total shift and phase there. -/
theorem cylinderFormula_of_marginals (hp : ∀ i, Measurable (p i)) (hS : ∀ i, MeasurableSet (S i))
    (hmem : ∀ y, ∀ᶠ i in atTop, p i y ∈ S i)
    (hu : ∀ i, Measurable (u i)) (hm : ∀ i, Measurable (χ i)) (hi : ∀ i, Integrable (χ i) (μ i))
    (h0 : ∀ i, ∀ x ∈ S i, u i x = 0) (h1 : ∀ i, ∀ x ∈ S i, χ i x = 1)
    (ha : ∀ i, 0 < a i) (hs : Summable fun i => ‖a i - 1‖)
    (hmap : ∀ n, (ν.restrict (referenceCylinder p S n)).map (fun y (i : Fin n) => p i y) =
      ENNReal.ofReal (referenceTail a n) • Measure.pi (fun i : Fin n => μ i)) :
    CylinderFormula ν (fun y => ∑' i, u i (p i y)) (fun y => ∏' i, χ i (p i y))
      (referenceCylinder p S) a (fun i => boxOperator (hu i) (hi i)) := by
  refine ⟨measurableSet_referenceCylinder hp hS, monotone_referenceCylinder p S,
    iUnion_referenceCylinder hmem, fun n => ?_, fun n F t => ?_⟩
  · rw [referenceCylinder_mass hp n (hmap n)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  · let q := fun y (i : Fin n) => p i y
    let g := fun x : ∀ i : Fin n, X i => (∏ i : Fin n, χ i (x i)) * F (t - ∑ i : Fin n, u i (x i))
    have hq : Measurable q := measurable_pi_iff.mpr fun i => hp i
    have hg : AEStronglyMeasurable g ((ν.restrict (referenceCylinder p S n)).map q) := by
      unfold q
      rw [hmap]
      exact (integrable_finite_box_product hu hm hi n F t).aestronglyMeasurable.smul_measure _
    calc
      _ = ∫ y in referenceCylinder p S n, g (q y) ∂ν := by
        apply setIntegral_congr_fun (measurableSet_referenceCylinder hp hS n)
        intro y hy
        dsimp only
        rw [tsum_eq_sum_of_mem_referenceCylinder h0 hy, tprod_eq_prod_of_mem_referenceCylinder h1 hy]
      _ = ∫ x, g x ∂(ν.restrict (referenceCylinder p S n)).map q :=
        (integral_map hq.aemeasurable hg).symm
      _ = _ := by
        unfold q
        rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (referenceTail_pos ha hs n).le,
          Complex.real_smul, regularProduct_boxOperator_eq_integral hu hm hi n F t]

end Manin
