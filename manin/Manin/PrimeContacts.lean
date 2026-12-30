import Manin.Regularization
import Manin.PartitionOperator
import Manin.AtomicShift

/-! §3, Lemma 3.3. Keep all prime factors in the correcting product.
Only degree-one factors occur in the first-order approximation.
The intended r is the reciprocal of the residue field size. -/

namespace Manin

open MeasureTheory Filter
open scoped BoundedContinuousFunction

variable {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]

noncomputable def degreeOneShift (d : ℕ) (w : W) (z : ℂ) : ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ)) :=
  if d = 1 then atomShift w z else 0

theorem degreeOneShift_bounds {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    {d : ℕ} (hd : 0 < d) (w : W) {z : ℂ} (hz : ‖z‖ ≤ r ^ d) :
    ‖atomShift w z‖ ≤ r ∧ ‖degreeOneShift d w z‖ ≤ r ∧
      ‖atomShift w z - degreeOneShift d w z‖ ≤ r ^ 2 := by
  have h := (norm_atomShift_le w z).trans hz
  have h1 : ‖atomShift w z‖ ≤ r := h.trans (by
    simpa using pow_le_pow_of_le_one hr hr1 (show 1 ≤ d from hd))
  refine ⟨h1,?_⟩
  unfold degreeOneShift
  split
  · exact ⟨h1, by simpa using sq_nonneg r⟩
  · rw [sub_zero, norm_zero]
    exact ⟨hr,h.trans (pow_le_pow_of_le_one hr hr1 (by omega))⟩

variable [PartialOrder W] [IsOrderedAddMonoid W] [(atTop : Filter W).IsCountablyGenerated]

theorem corrected_mass (A : ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))) (w : ℕ → W) (z : ℕ → ℂ) (m : ℕ) :
    (A * localTheta (fun i => atomShift (w i) (z i)) m) 1 0 =
      A 1 0 * ∏ i ∈ Finset.range m, (1 - z i) := by
  obtain ⟨hp,he⟩ := preservesBoxLimit_theta (m := m)
    (fun i _ => preservesBoxLimit_of_kernel (hasKernel_atomShift (w i) (z i)))
  change (A.comp (localTheta _ m)) 1 0 = _
  rw [boxMass_comp _ hp.1, he]
  simp only [atomShift_mass]

theorem regularizedLimit_of_prime_contacts [MeasurableAdd₂ W]
    {A : ℕ → ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))} {d : ℕ → ℕ → ℕ} {w : ℕ → ℕ → W} {z : ℕ → ℕ → ℂ}
    {m : ℕ → ℕ} {N : ℕ} {r δ : ℕ → ℝ} {E : ℕ → ComplexMeasure W}
    (ha : ∀ v, HasKernel (A v)) (hm : ∀ v, m v ≤ N)
    (hr : ∀ v, 0 ≤ r v) (hr1 : ∀ v, r v ≤ 1)
    (hd : ∀ v i, i < m v → 0 < d v i)
    (hz : ∀ v i, i < m v → ‖z v i‖ ≤ r v ^ d v i)
    (he : ∀ v, KernelMeasure (A v - (1 + ∑ i ∈ Finset.range (m v),
      degreeOneShift (d v i) (w v i) (z v i))) (E v))
    (hb : ∀ v, PartitionVariationLE (E v) (δ v))
    (hs : Summable fun v => δ v + r v ^ 2) :
    RegularizedLimit (fun v => A v * localTheta
      (fun i => atomShift (w v i) (z v i)) (m v)) := by
  have h v i hi := degreeOneShift_bounds (hr v) (hr1 v) (hd v i hi) (w v i) (hz v i hi)
  exact regularizedLimit_of_first_contacts ha
    (fun v i _ => hasKernel_atomShift (w v i) (z v i)) hm hr hr1
    (fun v i hi => (h v i hi).1) (fun v i hi => (h v i hi).2.1)
    (fun v i hi => (h v i hi).2.2) (fun v => op_norm_of_partition (he v) (hb v)) hs

end Manin
