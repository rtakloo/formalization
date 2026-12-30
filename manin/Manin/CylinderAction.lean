import Manin.FiniteVolumes
import Manin.Cylinder
import Manin.Majorant

/-! §3. From finite good-place integrals to uniform boundedness of
the untwisted volumes, then to convergence for a measurable twist. -/

namespace Manin

open MeasureTheory Filter Set Topology
open scoped BoundedContinuousFunction ENNReal

variable {W Y : Type*} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace Y]

/-- The finite calculation is stated on each cylinder. Its tail factor is
the product of the original reference masses. -/
def CylinderFormula (μ : Measure Y) (u : Y → W) (ξ : Y → ℂ)
    (E : ℕ → Set Y) (a : ℕ → ℝ) (A : ℕ → ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))) : Prop :=
  (∀ n, MeasurableSet (E n)) ∧ Monotone E ∧ (⋃ n, E n) = univ ∧
  (∀ n, μ (E n) ≠ ⊤) ∧ ∀ n (F : W →ᵇ ℂ) t,
    (∫ y in E n, ξ y * F (t - u y) ∂μ) = (referenceTail a n : ℂ) * regularProduct A n F t

/-- A limit of the finite products for each test at every fixed center,
with one bounded continuous output and its translated limit. -/
def FiniteVolumeLimit [Preorder W] (a : ℕ → ℝ)
    (A : ℕ → ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))) (dw : Measure W) (b : ℂ) : Prop :=
  ∀ ψ : W → ℂ, Continuous ψ → HasCompactSupport ψ →
    ∃ F G : W →ᵇ ℂ, (∀ t, F t = ψ (-t)) ∧
      (∀ t, Tendsto (fun n => (referenceTail a n : ℂ) * regularProduct A n F t)
        atTop (𝓝 (G t))) ∧ Tendsto G atTop (𝓝 (b * ∫ x, ψ x ∂dw))

variable [Preorder W] {μ : Measure Y} {u : Y → W} {ξ : Y → ℂ} {E : ℕ → Set Y}
    {a : ℕ → ℝ} {A : ℕ → ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))} {dw : Measure W} {b : ℂ}

theorem translatedMajorants_of_cylinders (hu : Measurable u)
    (he : CylinderFormula μ u (fun _ => 1) E a A) (hv : FiniteVolumeLimit a A dw b) :
    TranslatedMajorants μ u := by
  obtain ⟨hm,hmono,hU,hfin,hE⟩ := he
  intro f hc hk hn
  have hkc : HasCompactSupport (fun x => (f x : ℂ)) := by
    apply HasCompactSupport.of_support_subset_isCompact (show IsCompact (tsupport f) from hk)
    exact fun x hx => subset_closure (show f x ≠ 0 from fun h =>
      hx (by simp [h]))
  obtain ⟨F,G,hF,hG,_⟩ := hv _ (Complex.continuous_ofReal.comp hc) hkc
  refine ⟨‖G‖,fun t => ?_⟩
  have hf : Measurable (fun y => f (u y - t)) := hc.measurable.comp ((continuous_id.sub (continuous_const (y := t))).measurable.comp hu)
  have hi (n : ℕ) : IntegrableOn (fun y => f (u y - t)) (E n) μ := by
    letI : IsFiniteMeasure (μ.restrict (E n)) := isFiniteMeasure_restrict.mpr (hfin n)
    refine (integrable_const ‖F‖).mono' hf.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    simpa only [hF,neg_sub,Function.comp_apply,Complex.norm_real] using F.norm_coe_le_norm (t - u y)
  have ht : Tendsto (fun n => ∫ y in E n, f (u y - t) ∂μ) atTop (𝓝 (G t).re) := by
    refine (Complex.continuous_re.continuousAt.tendsto.comp (hG t)).congr'
      (Eventually.of_forall fun n => ?_)
    change ((referenceTail a n : ℂ) * regularProduct A n F t).re = _
    rw [← hE]
    simp only [one_mul,hF,neg_sub,Function.comp_apply,integral_complex_ofReal,Complex.ofReal_re]
  obtain ⟨hfi,hfe⟩ := integrable_of_cylinder_limit hm hmono hU hf (fun _ => hn _) hi ht
  exact ⟨hfi,hfe.trans_le ((Complex.re_le_norm _).trans (G.norm_coe_le_norm t))⟩

theorem translated_twist_of_cylinders (hu : Measurable u) (hξ : Measurable ξ)
    (hn : ∀ y, ‖ξ y‖ ≤ 1) (hb : TranslatedMajorants μ u)
    (he : CylinderFormula μ u ξ E a A) (hv : FiniteVolumeLimit a A dw b)
    {ψ : W → ℂ} (hc : Continuous ψ) (hk : HasCompactSupport ψ) :
    ∃ G : W →ᵇ ℂ, (∀ t, (∫ y, ξ y * ψ (u y - t) ∂μ) = G t) ∧
      Tendsto G atTop (𝓝 (b * ∫ x, ψ x ∂dw)) := by
  obtain ⟨hm,hmono,hU,_,hE⟩ := he
  obtain ⟨F,G,hF,hG,hg⟩ := hv ψ hc hk
  obtain ⟨_,_,hi⟩ := twisted_test_of_majorants hu hb hc hk hξ hn
  refine ⟨G,fun t => ?_,hg⟩
  have hfi : IntegrableOn (fun y => ξ y * ψ (u y - t)) (⋃ n, E n) μ := by
    rw [hU,integrableOn_univ]
    exact (hi t).1
  have ht := tendsto_setIntegral_of_monotone hm hmono hfi
  rw [hU,setIntegral_univ] at ht
  refine tendsto_nhds_unique ht ((hG t).congr' (Eventually.of_forall fun n => ?_))
  rw [← hE]
  simp only [hF,neg_sub]

end Manin
