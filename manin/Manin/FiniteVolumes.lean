import Manin.Exhaustion
import Manin.ReferenceTail

/-! §3. Finite good-place products with a common enumeration.
Their limiting action is a bounded continuous function of the center. -/

namespace Manin

open MeasureTheory Filter Set Topology
open scoped BoundedContinuousFunction

variable {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
    [PartialOrder W] [IsOrderedAddMonoid W] [(atTop : Filter W).IsCountablyGenerated]

/-- The convergence and support data needed for passing from finite
products to compact tests. The geometric inversion requires strict
contraction even though first-order cancellation allows equality. -/
def GoodFactors (A : ℕ → ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))) (m : ℕ → ℕ)
    (w : ℕ → ℕ → W) (z : ℕ → ℕ → ℂ) : Prop :=
  (∀ v, HasKernel (A v)) ∧ (∀ v, RespectsLowerSets (A v)) ∧
  (∀ v, ∀ i < m v, 0 ≤ w v i) ∧ (∀ v, ∀ i < m v, ‖z v i‖ < 1) ∧
  RegularizedLimit (fun v => A v * localTheta
    (fun i => atomShift (w v i) (z v i)) (m v))

variable {A : ℕ → ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))} {m : ℕ → ℕ}
    {w : ℕ → ℕ → W} {z : ℕ → ℕ → ℂ}

theorem goodFactors_of_contacts [MeasurableAdd₂ W] {d : ℕ → ℕ → ℕ}
    {N : ℕ} {r δ : ℕ → ℝ} {E : ℕ → ComplexMeasure W}
    (ha : ∀ v, HasKernel (A v)) (hl : ∀ v, RespectsLowerSets (A v))
    (hw : ∀ v, ∀ i < m v, 0 ≤ w v i)
    (hm : ∀ v, m v ≤ N) (hr : ∀ v, 0 ≤ r v) (hr1 : ∀ v, r v < 1)
    (hd : ∀ v i, i < m v → 0 < d v i)
    (hz : ∀ v i, i < m v → ‖z v i‖ ≤ r v ^ d v i)
    (he : ∀ v, KernelMeasure (A v - (1 + ∑ i ∈ Finset.range (m v),
      degreeOneShift (d v i) (w v i) (z v i))) (E v))
    (hb : ∀ v, PartitionVariationLE (E v) (δ v))
    (hs : Summable fun v => δ v + r v ^ 2) :
    GoodFactors A m w z := by
  refine ⟨ha,hl,hw,?_,regularizedLimit_of_prime_contacts ha hm hr
    (fun v => (hr1 v).le) hd hz he hb hs⟩
  intro v i hi
  exact (hz v i hi).trans_lt (pow_lt_one₀ (hr v) (hr1 v) (hd v i hi).ne')

/-- The same limiting operator works for all tests and their translated
limits. The last assertion is independent of whether a limit at infinity
has yet been proved for D. -/
theorem exists_good_operator [MeasurableAdd₂ W] (h : GoodFactors A m w z)
    {a : ℕ → ℝ} (hp : ∀ v, 0 < a v) (hs : Summable fun v => ‖a v - 1‖) :
    ∃ R : (W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ), PreservesBoxLimit R ∧
      Tendsto (fun n => ∏ v ∈ Finset.range n,
        (A v 1 0 * ∏ i ∈ Finset.range (m v), (1 - z v i))) atTop (𝓝 (R 1 0)) ∧
      ∀ (F D : W →ᵇ ℂ) (t : W),
      (∀ᶠ n in atTop, ∀ s ≤ t, regularProduct
        (fun v => localInverse (w v) (z v) (m v)) n F s = D s) →
      Tendsto (fun n => (referenceTail a n : ℂ) * regularProduct A n F t)
        atTop (𝓝 (R D t)) := by
  obtain ⟨ha,hl,hw,hz,R,M,μ,_,ht,hR,_,_,he,hb⟩ := h
  refine ⟨R,hR,?_,fun F D t hD =>
    tendsto_corrected_action ha hl hw hz ht (tendsto_referenceTail_complex hp hs) hD⟩
  simpa only [corrected_mass,he] using hb

end Manin
