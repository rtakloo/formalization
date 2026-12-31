import Manin.ComplexGroup
import Manin.Removal
import Manin.Untwist
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Corollary 6.4, evaluation at the identity. Retain the filter of
translates when passing from the uniform limit to the discrete sums
in (4.1), before specializing to an individual logarithmic ray. -/

namespace Manin

open Filter Topology MeasureTheory

variable {G A V : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace A]
    [MeasurableSpace A] [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    {Γ : Subgroup G} {D : CountingData Γ A V} {κ : V →L[ℝ] ℝ} {u : G → V} {ξ : G → A}
    (H : GroupHeight D κ u ξ)

include H

theorem groupWeight_one_eq_complexWeight (φ : A → ℂ) (ψ : V → ℂ) (t : V) (γ : Γ) :
    groupWeight κ u ξ φ ψ t ((γ : G) * 1) = complexWeight D φ ψ t γ := by
  rw [groupWeight, complexWeight, mul_one, H.rational, H.adelic, H.pairing,
    Real.exp_neg, Real.exp_log (D.height_pos γ), mul_assoc, mul_comm]

variable {dw : Measure V} {l : Filter V} (hβ : D.beta = 1)
    (hw : ∀ (φ : A → ℂ) (ψ : V → ℂ), Continuous φ → Continuous ψ → HasCompactSupport ψ →
      TendstoUniformly (fun t g => ∑' γ : Γ, groupWeight κ u ξ φ ψ t ((γ : G) * g))
        (fun _ => (∫ a, φ a ∂D.omega) * ∫ w, ψ w ∂dw) l)

include hw in
/-- No order on the space of centers is needed. The parameter may
include a direction varying with the radius. -/
theorem nil_tendsto_complexWeight {J : Type*} {p : Filter J} {f : J → V}
    (hf : Tendsto f p l) {φ : A → ℂ} {ψ : V → ℂ}
    (hφ : Continuous φ) (hψ : Continuous ψ) (hk : HasCompactSupport ψ) :
    Tendsto (fun j => ∑' γ, complexWeight D φ ψ (f j) γ) p
      (𝓝 ((∫ a, φ a ∂D.omega) * (∫ w, ψ w ∂dw))) := by
  refine (((hw φ ψ hφ hψ hk).tendsto_at 1).comp hf).congr' ?_
  exact Eventually.of_forall fun j => tsum_congr (groupWeight_one_eq_complexWeight H φ ψ (f j))

include hβ hw

/-- For unipotent groups the arithmetic coefficient is one. Embedding
the real-valued height test into ℂ gives the §4 hypothesis. -/
theorem translatedAlong_of_nil_uniform
    {J : Type*} {p : Filter J} {f : J → V} (hf : Tendsto f p l) :
    TranslatedAlong D dw p f := by
  intro φ g hφ hg hk
  have hψ : Continuous (fun v => (g v : ℂ)) := Complex.continuous_ofReal.comp hg
  have hψk : HasCompactSupport (fun v => (g v : ℂ)) :=
    hk.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have ht := nil_tendsto_complexWeight H hw hf hφ hψ hψk
  rw [integral_complex_ofReal] at ht
  rw [hβ, Complex.ofReal_one, one_mul]
  refine ht.congr' (Eventually.of_forall fun j => tsum_congr fun γ => ?_)
  simp [complexWeight, translatedWeight, div_eq_mul_inv, mul_assoc]

theorem translatedAt_of_nil_uniform
    {w : V} (hf : Tendsto (fun B : ℝ => Real.log B • w) atTop l) :
    TranslatedAt D dw w :=
  translatedAlong_of_nil_uniform H hβ hw hf

end Manin
