import Manin.GoodVolumes

/-! §3, (3.5). Evaluate the regularized operator on the bounded ideal
sum. The corrected finite products and the integrals on the increasing
cylinders have the same limit. -/

namespace Manin

open Filter MeasureTheory Topology
open scoped BoundedContinuousFunction

variable {I α Y : Type*} [Fintype I] [MeasurableSpace Y] {μ : Measure Y}
    {u : Y → I → ℝ} {ξ : Y → ℂ} {E : ℕ → Set Y} {a : ℕ → ℝ}
    {A : ℕ → (((I → ℝ) →ᵇ ℂ) →L[ℂ] ((I → ℝ) →ᵇ ℂ))}
    {R : ((I → ℝ) →ᵇ ℂ) →L[ℂ] ((I → ℝ) →ᵇ ℂ)}
    {m : ℕ → ℕ} {w : ℕ → ℕ → I → ℝ} {z : ℕ → ℕ → ℂ}
    {ℓ : α → I → ℝ} {weight : α → ℂ}
    (hu : Measurable u) (hξ : Measurable ξ) (hn : ∀ y, ‖ξ y‖ ≤ 1)
    (hb : TranslatedMajorants μ u)

include hu hξ hn hb

theorem integrable_compact_of_majorants (ψ : (I → ℝ) → ℂ)
    (hc : Continuous ψ) (hk : HasCompactSupport ψ) : Integrable (fun y => ξ y * ψ (u y)) μ := by
  obtain ⟨_, _, hi⟩ := twisted_test_of_majorants hu hb hc hk hξ hn
  simpa only [sub_zero] using (hi 0).1

theorem compact_expansion_of_cylinders (he : CylinderFormula μ u ξ E a A)
    (ha : ∀ i, 0 < a i) (hs : Summable fun i => ‖a i - 1‖)
    (haK : ∀ v, HasKernel (A v)) (hL : ∀ v, RespectsLowerSets (A v))
    (hw : ∀ v, ∀ i < m v, 0 ≤ w v i) (hz : ∀ v, ∀ i < m v, ‖z v i‖ < 1)
    (ht : Tendsto (regularProduct (fun v => A v * localTheta
      (fun i => atomShift (w v i) (z v i)) (m v))) atTop (𝓝 R))
    (hix : EulerIndexing ℓ weight m w z) (hf : ∀ b, {i | ℓ i ≤ b}.Finite)
    (hD : ∀ ψ : (I → ℝ) → ℂ, Continuous ψ → HasCompactSupport ψ →
      ∃ D : (I → ℝ) →ᵇ ℂ, ∀ t, D t = ∑' i, weight i * ψ (ℓ i - t)) :
    ∀ ψ : (I → ℝ) → ℂ, Continuous ψ → HasCompactSupport ψ →
      ∃ D : (I → ℝ) →ᵇ ℂ, (∀ t, D t = ∑' i, weight i * ψ (ℓ i - t)) ∧
        (∫ y, ξ y * ψ (u y) ∂μ) = R D 0 := by
  intro ψ hc hk
  obtain ⟨F, hF⟩ := exists_reflected_test hc hk
  obtain ⟨D, hd⟩ := hD ψ hc hk
  refine ⟨D, hd, ?_⟩
  obtain ⟨hm, hmono, hU, _, hE⟩ := he
  have hi : IntegrableOn (fun y => ξ y * ψ (u y)) (⋃ n, E n) μ := by
    rw [hU, integrableOn_univ]
    exact integrable_compact_of_majorants hu hξ hn hb ψ hc hk
  have hlim := tendsto_setIntegral_of_monotone hm hmono hi
  rw [hU, setIntegral_univ] at hlim
  have hact := tendsto_corrected_action haK hL hw hz ht (tendsto_referenceTail_complex ha hs)
    (F := F) (D := D) (t := 0) (by
      filter_upwards [eventually_inverse_eq_ideal hix hz hf hk hF 0] with n hn s hs'
      exact (hn s hs').trans (hd s).symm)
  refine tendsto_nhds_unique hlim (hact.congr' (Eventually.of_forall fun n => ?_))
  rw [← hE]
  simp only [hF, zero_sub, neg_neg]

end Manin
