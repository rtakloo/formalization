import Manin.KernelRecovery
import Manin.CompactExpansion
import Manin.BorelExpansion

/-! §3, (3.5). Identify the measure in the bounded Borel identity
with the same limit in total variation as in the regularization. -/

namespace Manin
open MeasureTheory Filter Set Topology
open scoped BoundedContinuousFunction

variable {I : Type} [Fintype I] {α Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {u : Y → I → ℝ} {ξ : Y → ℂ} {E : ℕ → Set Y} {a : ℕ → ℝ}
    {A : ℕ → (((I → ℝ) →ᵇ ℂ) →L[ℂ] ((I → ℝ) →ᵇ ℂ))}
    {m : ℕ → ℕ} {w : ℕ → ℕ → I → ℝ} {z : ℕ → ℕ → ℂ}
    {ℓ : α → I → ℝ} {weight : α → ℂ}

def BorelExpansion (μ : Measure Y) (u : Y → I → ℝ) (ξ : Y → ℂ)
    (ℓ : α → I → ℝ) (weight : α → ℂ)
    (T : ℕ → (((I → ℝ) →ᵇ ℂ) →L[ℂ] ((I → ℝ) →ᵇ ℂ))) : Prop :=
  ∃ (M : ℕ → ComplexMeasure (I → ℝ)) (ν : ComplexMeasure (I → ℝ)),
    (∀ n, KernelMeasure (regularProduct T n) (M n)) ∧ VariationLimit M ν ∧
    (∀ s, MeasurableSet s → Disjoint s (Ici 0) → ν s = 0) ∧
    ∀ s, MeasurableSet s → Bornology.IsBounded s →
      IntegrableOn ξ (u ⁻¹' s) μ ∧
      HasSum (fun i => weight i * ν ((fun x => x + ℓ i) ⁻¹' s))
        (∫ y in u ⁻¹' s, ξ y ∂μ)

theorem borelExpansion_of_cylinders (hu : Measurable u) (hξ : Measurable ξ)
    (hn : ∀ y, ‖ξ y‖ ≤ 1) (hb : TranslatedMajorants μ u)
    (he : CylinderFormula μ u ξ E a A)
    (ha : ∀ i, 0 < a i) (hs : Summable fun i => ‖a i - 1‖)
    (hg : GoodFactors A m w z)
    (hix : EulerIndexing ℓ weight m w z) (hf : ∀ b, {i | ℓ i ≤ b}.Finite)
    (hD : ∀ ψ : (I → ℝ) → ℂ, Continuous ψ → HasCompactSupport ψ →
      ∃ D : (I → ℝ) →ᵇ ℂ, ∀ t, D t = ∑' i, weight i * ψ (ℓ i - t)) :
    BorelExpansion μ u ξ ℓ weight (fun v => A v * localTheta
      (fun i => atomShift (w v i) (z v i)) (m v)) := by
  obtain ⟨haK,hL,hw,hz,R,M,ν,hM,ht,_,hν,hvar,_⟩ := hg
  have hr := kernelMeasure_of_limit hM ht hν
  have hl : RespectsLowerSets R :=
    respectsLowerSets_of_tendsto (respectsLowerSets_regularProduct fun v =>
      respectsLowerSets_comp (hL v) (respectsLowerSets_theta_atoms (z v) (hw v))) ht
  refine ⟨M,ν,hM,hvar,fun _ => kernelMeasure_orthant hr hl isClosed_Ici,fun s hm hb' => ⟨?_,?_⟩⟩
  · obtain ⟨g,hg,hk,h1⟩ := exists_compact_cutoff_of_bounded hb'
    have hi := integrable_compact_of_majorants hu hξ hn hb g hg hk
    refine hi.integrableOn.congr_fun (fun ⦃y⦄ hy => ?_) (hu hm)
    change ξ y * g (u y) = ξ y
    rw [show g (u y) = 1 from h1 hy, mul_one]
  exact borel_expansion_of_compact_tests hu (integrable_compact_of_majorants hu hξ hn hb)
    hr hl hf (compact_expansion_of_cylinders hu hξ hn hb he ha hs haK hL hw hz ht hix hf hD)
    hm hb'

end Manin
