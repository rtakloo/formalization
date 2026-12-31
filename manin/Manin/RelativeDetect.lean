import Manin.RelativeMaximum
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Lemma 9.1, Step 3. Keep the chosen differential on regular functions.
Its linear extension to arbitrary functions is used only to compare values. -/

namespace Manin

variable {Z K : Type*} [Field K] {M : Submodule K (Z → K)}

theorem relative_extend (h1 : (1 : Z → K) ∈ M) (D : M →ₗ[K] K)
    (hD : D ⟨1, h1⟩ = 0) :
    ∃ L : (Z → K) →ₗ[K] K, L.comp M.subtype = D ∧ L 1 = 0 ∧
      ∀ c : K, L (fun _ => c) = 0 := by
  obtain ⟨L, hL⟩ := D.exists_extend
  have he : L 1 = 0 := (LinearMap.congr_fun hL ⟨1, h1⟩).trans hD
  refine ⟨L, hL, he, fun c => ?_⟩
  have hc : (fun _ : Z => c) = c • (1 : Z → K) := by
    funext z
    rw [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  rw [hc, map_smul, he, smul_zero]

variable {I T : Type*} [CommGroup T]

theorem relativeQ_restrict (s : Finset I) (χ : I → T →* K) (h : I → M)
    {L : (Z → K) →ₗ[K] K} {D : M →ₗ[K] K} (hL : L.comp M.subtype = D) :
    relativeQ s χ (fun i => (h i).val) L = relativeQ s χ h D := by
  funext b
  unfold relativeQ
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun c => χ i b * c) (LinearMap.congr_fun hL (h i))

/-- The test set records the admissible tangent differentials. The choice
of extension does not change the exceptional locus defined by Q. -/
theorem relative_detect (s : Finset I) (m : I → ℕ) (χ : I → T →* K) (h : I → M)
    (hχ : Set.InjOn χ (↑s : Set I)) (hp : ∃ i ∈ s, 0 < m i)
    (test : Set (M →ₗ[K] K)) (h1 : (1 : Z → K) ∈ M)
    (hz : ∀ D ∈ test, D ⟨1, h1⟩ = 0)
    (hd : ∀ i ∈ s, 0 < m i → ∃ D ∈ test, D (h i) ≠ 0) :
    ∃ (d : ℕ) (D : M →ₗ[K] K) (L : (Z → K) →ₗ[K] K),
      0 < d ∧ (∀ i ∈ s, m i ≤ d) ∧ D ∈ test ∧ L.comp M.subtype = D ∧ L 1 = 0 ∧
      let top := s.filter (fun i => m i = d)
      top.Nonempty ∧ relativeQ top χ h D ≠ 0 ∧
        relativeQ top χ (fun i => (h i).val) L = relativeQ top χ h D ∧
        relativeLeading top χ h ≠ 0 ∧
        ∀ b, relativeQ top χ h D b ≠ 0 → D (relativeLeading top χ h b) ≠ 0 ∧
          ∃ z z' : Z, (∑ i ∈ top, χ i b * (h i).val z) ≠ ∑ i ∈ top, χ i b * (h i).val z' := by
  obtain ⟨d, D, hpos, hmax, htest, htop, hq, hvar, hlead⟩ :=
    relative_maximum s m χ h hχ hp test hd
  obtain ⟨L, hL, hL1, _⟩ := relative_extend h1 D (hz D htest)
  let top := s.filter (fun i => m i = d)
  have he := relativeQ_restrict top χ h hL
  refine ⟨d, D, L, hpos, hmax, htest, hL, hL1, htop, hq, he, hlead, fun b hb =>
    ⟨(hvar b hb).1, ?_⟩⟩
  have hb' : relativeQ top χ (fun i => (h i).val) L b ≠ 0 := by
    rw [he]
    exact hb
  exact relative_fiber_variation hL1 hb'

end Manin
