import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! §3. The increasing reference cylinders exhaust the restricted product.
On each cylinder, the global shift and phase are finite expressions. -/

namespace Manin

open Filter

variable {Y : Type*} {X : ℕ → Type*} {W : Type*} [NormedAddCommGroup W]

/-- The coordinates from n onwards all lie in their reference sets. -/
def referenceCylinder (p : ∀ i, Y → X i) (S : ∀ i, Set (X i)) (n : ℕ) : Set Y :=
  {y | ∀ i ≥ n, p i y ∈ S i}

variable {p : ∀ i, Y → X i} {S : ∀ i, Set (X i)}
    {u : ∀ i, X i → W} {ξ : ∀ i, X i → ℂ}

theorem measurableSet_referenceCylinder [MeasurableSpace Y] [∀ i, MeasurableSpace (X i)]
    (hp : ∀ i, Measurable (p i)) (hS : ∀ i, MeasurableSet (S i)) (n : ℕ) :
    MeasurableSet (referenceCylinder p S n) := by
  have he : referenceCylinder p S n = ⋂ i : ℕ, ⋂ (_ : i ≥ n), p i ⁻¹' S i := by
    ext y
    simp only [referenceCylinder, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage]
  rw [he]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => hp i (hS i)

theorem monotone_referenceCylinder (p : ∀ i, Y → X i) (S : ∀ i, Set (X i)) :
    Monotone (referenceCylinder p S) := by
  intro n m hnm y hy i hi
  exact hy i (hnm.trans hi)

theorem eventually_mem_referenceCylinder (h : ∀ y, ∀ᶠ i in atTop, p i y ∈ S i) (y : Y) :
    ∀ᶠ n in atTop, y ∈ referenceCylinder p S n := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 (h y)
  exact (eventually_ge_atTop n).mono fun _ hnm => monotone_referenceCylinder p S hnm hn

theorem iUnion_referenceCylinder (h : ∀ y, ∀ᶠ i in atTop, p i y ∈ S i) :
    (⋃ n, referenceCylinder p S n) = Set.univ := by
  exact Set.eq_univ_of_forall fun y =>
    Set.mem_iUnion.mpr (eventually_mem_referenceCylinder h y).exists

theorem tsum_eq_sum_of_mem_referenceCylinder (h0 : ∀ i, ∀ x ∈ S i, u i x = 0)
    {n : ℕ} {y : Y} (hy : y ∈ referenceCylinder p S n) :
    (∑' i, u i (p i y)) = ∑ i : Fin n, u i (p i y) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => u i (p i y)) n]
  exact tsum_eq_sum fun i hi => h0 i _ (hy i (le_of_not_gt (mt Finset.mem_range.mpr hi)))

theorem tprod_eq_prod_of_mem_referenceCylinder (h1 : ∀ i, ∀ x ∈ S i, ξ i x = 1)
    {n : ℕ} {y : Y} (hy : y ∈ referenceCylinder p S n) :
    (∏' i, ξ i (p i y)) = ∏ i : Fin n, ξ i (p i y) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => ξ i (p i y)) n]
  exact tprod_eq_prod fun i hi => h1 i _ (hy i (le_of_not_gt (mt Finset.mem_range.mpr hi)))

variable [MeasurableSpace Y] [∀ i, MeasurableSpace (X i)]

theorem measurable_reference_shift [MeasurableSpace W] [BorelSpace W] [MeasurableAdd₂ W]
    (hp : ∀ i, Measurable (p i)) (hu : ∀ i, Measurable (u i))
    (h0 : ∀ i, ∀ x ∈ S i, u i x = 0) (h : ∀ y, ∀ᶠ i in atTop, p i y ∈ S i) :
    Measurable (fun y => ∑' i, u i (p i y)) := by
  refine measurable_of_tendsto_metrizable (f := fun n y => ∑ i : Fin n, u i (p i y))
    (fun n => Finset.measurable_sum _ fun i _ => (hu i).comp (hp i)) (tendsto_pi_nhds.mpr ?_)
  intro y
  exact tendsto_const_nhds.congr' ((eventually_mem_referenceCylinder h y).mono
    fun _ hy => tsum_eq_sum_of_mem_referenceCylinder h0 hy)

theorem measurable_reference_phase (hp : ∀ i, Measurable (p i)) (hξ : ∀ i, Measurable (ξ i))
    (h1 : ∀ i, ∀ x ∈ S i, ξ i x = 1) (h : ∀ y, ∀ᶠ i in atTop, p i y ∈ S i) :
    Measurable (fun y => ∏' i, ξ i (p i y)) := by
  refine measurable_of_tendsto_metrizable (f := fun n y => ∏ i : Fin n, ξ i (p i y))
    (fun n => Finset.measurable_prod _ fun i _ => (hξ i).comp (hp i)) (tendsto_pi_nhds.mpr ?_)
  intro y
  exact tendsto_const_nhds.congr' ((eventually_mem_referenceCylinder h y).mono
    fun _ hy => tprod_eq_prod_of_mem_referenceCylinder h1 hy)

end Manin
