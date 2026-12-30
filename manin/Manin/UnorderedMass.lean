import Manin.ContactSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! §3, Lemma 3.3. The grouped scalar factors give an unordered product.
The bound comes from evaluating the regularized operator on the constant
test one at the origin. Individual local integrals may vanish. -/

namespace Manin

open Filter Topology
open scoped BoundedContinuousFunction

variable {I : Type*} [Fintype I] {p : ℕ → ℕ} {q : ℕ → ℝ} {d : ℕ} {ε : ℝ}
    {A : ℕ → (((I → ℝ) →ᵇ ℂ) →L[ℂ] ((I → ℝ) →ᵇ ℂ))} {c : ℂ} {D : ℕ → ℂ}
    (hp : ∀ v, 2 ≤ p v) (hq : ∀ v, (p v : ℝ) ≤ q v)
    (hd : ∀ n, {v | p v = n}.encard ≤ d) (hε : 0 < ε)
    (h : ContactSeries q ε A c D)

include hp hq hd hε h

theorem summable_mass_errors_of_contacts :
    Summable (fun v => ‖A v 1 0 * D v - 1‖) := by
  letI := center_countably_generated I
  obtain ⟨N, m, f, w, z, δ, E, hN, hf, _, hz, he, hb, hδ, hD, _⟩ := h
  have hq' (v) : 1 < q v :=
    lt_of_lt_of_le (by exact_mod_cast (show 1 < p v from hp v)) (hq v)
  have hr (v) := inv_nonneg.mpr (zero_le_one.trans (hq' v).le)
  have hr1 (v) := inv_lt_one_of_one_lt₀ (hq' v)
  have hbound v i hi := degreeOneShift_bounds (hr v) (hr1 v).le
    (hf v i hi) (w v i) (hz v i hi)
  have hs := summable_regular_errors (A := A)
    (T := fun v i => atomShift (w v i) (z v i))
    (L := fun v i => degreeOneShift (f v i) (w v i) (z v i))
    hN hr (fun v => (hr1 v).le)
    (fun v i hi => (hbound v i hi).1) (fun v i hi => (hbound v i hi).2.1)
    (fun v i hi => (hbound v i hi).2.2)
    (fun v => op_norm_of_partition (he v) (hb v)) (summable_local_errors hp hq hd hε hδ)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => ?_) hs
  rw [← hD v, ← corrected_mass (A v) (w v) (z v) (m v)]
  let R := A v * localTheta (fun i => atomShift (w v i) (z v i)) (m v) - 1
  change ‖R 1 0‖ ≤ ‖R‖
  exact ((R 1).norm_coe_le_norm 0).trans ((R.le_opNorm 1).trans_eq (by rw [norm_one, mul_one]))

theorem multipliable_mass_of_contacts : Multipliable (fun v => A v 1 0 * D v) := by
  have hs := summable_mass_errors_of_contacts hp hq hd hε h
  simpa only [add_comm (1 : ℂ), sub_add_cancel] using
    multipliable_one_add_of_summable (f := fun v => A v 1 0 * D v - 1) hs

theorem hasProd_mass_of_contacts {b : ℂ}
    (ht : Tendsto (fun n => ∏ v ∈ Finset.range n, (A v 1 0 * D v)) atTop (𝓝 b)) :
    HasProd (fun v => A v 1 0 * D v) b :=
  (multipliable_mass_of_contacts hp hq hd hε h).hasProd_iff_tendsto_nat.mpr ht

end Manin
