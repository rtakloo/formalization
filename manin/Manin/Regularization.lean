import Manin.RegularKernel
import Manin.OperatorVariation

/-! §3, Lemma 3.3. Convergence in total variation of the regularized
products, with their masses and their action on translated limits. -/

namespace Manin

open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction

variable {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
    [MeasurableAdd₂ W] [PartialOrder W] [IsOrderedAddMonoid W]
    [(atTop : Filter W).IsCountablyGenerated]

/-- Take the same enumeration of places for the operators, the measures
and the product of masses. There is no nonvanishing condition on the masses. -/
def RegularizedLimit (A : ℕ → ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))) : Prop :=
  ∃ (R : ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))) (M : ℕ → ComplexMeasure W) (μ : ComplexMeasure W),
    (∀ n, KernelMeasure (regularProduct A n) (M n)) ∧
    Tendsto (regularProduct A) atTop (𝓝 R) ∧ PreservesBoxLimit R ∧
    UniformSetLimit M μ ∧ VariationLimit M μ ∧ μ univ = R 1 0 ∧
    Tendsto (fun n => ∏ k ∈ Finset.range n, A k 1 0) atTop (𝓝 (μ univ))

theorem regularizedLimit_of_summable {A : ℕ → ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))}
    (ha : ∀ n, HasKernel (A n)) (hs : Summable fun n => ‖A n - 1‖) :
    RegularizedLimit A := by
  obtain ⟨R,ht,hp,hm⟩ := exists_regular_limit
    (fun n => preservesBoxLimit_of_kernel (ha n)) hs
  choose M hM using fun n => exists_kernelMeasure (hasKernel_regularProduct ha n)
  obtain ⟨μ,hu,hv,he⟩ := variationLimit_of_kernelMeasure hM ht
  exact ⟨R,M,μ,hM,ht,hp,hu,hv,he,he.symm ▸ hm⟩

/-- First-order cancellation plus summable second-order remainders
suffices for the total variation limit in Step 2. -/
theorem regularizedLimit_of_first_contacts {A : ℕ → ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))} {T L : ℕ → ℕ → ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))}
    {m : ℕ → ℕ} {N : ℕ} {r δ : ℕ → ℝ}
    (ha : ∀ n, HasKernel (A n)) (ht : ∀ v i, i < m v → HasKernel (T v i))
    (hm : ∀ v, m v ≤ N) (hr : ∀ v, 0 ≤ r v) (hr1 : ∀ v, r v ≤ 1)
    (hT : ∀ v i, i < m v → ‖T v i‖ ≤ r v) (hL : ∀ v i, i < m v → ‖L v i‖ ≤ r v)
    (hTL : ∀ v i, i < m v → ‖T v i - L v i‖ ≤ r v ^ 2)
    (he : ∀ v, ‖A v - (1 + ∑ i ∈ Finset.range (m v), L v i)‖ ≤ δ v)
    (hs : Summable fun v => δ v + r v ^ 2) :
    RegularizedLimit (fun v => A v * localTheta (T v) (m v)) := by
  exact regularizedLimit_of_summable
    (fun v => hasKernel_comp (ha v) (hasKernel_theta (ht v)))
    (summable_regular_errors hm hr hr1 hT hL hTL he hs)

end Manin
