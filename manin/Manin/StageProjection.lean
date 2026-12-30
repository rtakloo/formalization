import Mathlib.Probability.ProductMeasure

/-! §3. Projection of the scaled product measure to the first n places. -/

namespace Manin

open MeasureTheory

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]

/-- The normalizing factors cancel in each finite marginal. No compatibility is
needed beyond the projection, and n may be zero. -/
theorem map_scaled_infinitePi_fin (p μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (p i)]
    [∀ i, IsFiniteMeasure (μ i)] (n : ℕ) (h : ∀ i < n, (μ i Set.univ) • p i = μ i) :
    ((∏ i ∈ Finset.range n, μ i Set.univ) • Measure.infinitePi p).map
      (fun x (i : Fin n) => x i) = Measure.pi (fun i : Fin n => μ i) := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  let t : ∀ i, Set (X i) := fun i => if hi : i < n then s ⟨i, hi⟩ else Set.univ
  have ht : ∀ i ∈ Finset.range n, MeasurableSet (t i) := by
    intro i hi
    simpa only [t, dif_pos (Finset.mem_range.mp hi)] using hs ⟨i, Finset.mem_range.mp hi⟩
  have he : (fun (x : ∀ i, X i) (i : Fin n) => x i) ⁻¹' Set.pi Set.univ s =
      Set.pi (Finset.range n) t := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Finset.mem_coe, Finset.mem_range]
    constructor
    · intro hx i hi
      simpa only [t, dif_pos hi] using hx ⟨i, hi⟩
    · intro hx i
      simpa only [t, dif_pos i.isLt] using hx i i.isLt
  rw [Measure.map_apply (measurable_pi_lambda _ fun i => measurable_pi_apply i.val)
    (MeasurableSet.univ_pi hs), he, Measure.smul_apply, smul_eq_mul,
    Measure.infinitePi_pi p ht, ← Finset.prod_mul_distrib,
    ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  simpa only [Measure.smul_apply, smul_eq_mul, t, dif_pos i.isLt] using
    congrArg (fun ν : Measure (X i) => ν (t i)) (h i i.isLt)

end Manin
