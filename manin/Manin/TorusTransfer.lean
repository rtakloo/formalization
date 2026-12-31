import Manin.TorusPush
import Manin.BumpMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Proposition 8.4. Transfer integrability together with the integral.
Take real values for the positive majorant and complex values for the limit. -/

namespace Manin

open MeasureTheory Filter

variable {G N E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G] [WeaklyLocallyCompactSpace G]
    [MeasurableSpace N] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem torus_transfer_density {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {P : A → B} {d : B → ℝ} {j : A → ℝ}
    (hP : Measurable P) (hd : Measurable d) (hdn : ∀ b, 0 ≤ d b)
    (hj : Measurable j) (hjn : ∀ a, 0 ≤ j a)
    (he : ν.withDensity (fun x => ENNReal.ofReal (d x)) = (μ.withDensity (fun y => ENNReal.ofReal (j y))).map P)
    (g : B → E) (hi : Integrable (fun b => d b • g b) ν) :
    Integrable (fun a => j a • g (P a)) μ ∧
    (∫ b, d b • g b ∂ν) = ∫ a, j a • g (P a) ∂μ := by
  have hd' : ∀ᵐ b ∂ν, ENNReal.ofReal (d b) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hi' : Integrable g (bumpMeasure ν d) := by
    rw [bumpMeasure, integrable_withDensity_iff_integrable_smul' hd.ennreal_ofReal hd']
    simp_rw [ENNReal.toReal_ofReal (hdn _)]
    exact hi
  have hleft : (∫ b, g b ∂bumpMeasure ν d) = ∫ b, d b • g b ∂ν := by
    rw [bumpMeasure, integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal hd']
    simp_rw [ENNReal.toReal_ofReal (hdn _)]
  have ht : ∀ᵐ a ∂μ, ENNReal.ofReal (j a) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [bumpMeasure,he] at hi' hleft
  have hg := hi'.aestronglyMeasurable
  rw [integrable_map_measure hg hP.aemeasurable,
    integrable_withDensity_iff_integrable_smul' hj.ennreal_ofReal ht] at hi'
  rw [integral_map hP.aemeasurable hg,
    integral_withDensity_eq_integral_toReal_smul hj.ennreal_ofReal ht] at hleft
  simp_rw [ENNReal.toReal_ofReal (hjn _)] at hi' hleft
  exact ⟨hi',hleft.symm⟩

theorem torus_transfer (dg : Measure G) (dn : Measure N)
    [SFinite dg] [SFinite dn] [dg.IsMulLeftInvariant]
    {Γ : Subgroup G} [Countable Γ] [DiscreteTopology Γ] [MeasurableSingletonClass Γ]
    (hΓ : IsClosed (Γ : Set G))
    {f : G → ℝ} (hf : Continuous f) (hk : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x)
    {c : G → N → N} {j : G → ℝ} (hc : Measurable (Function.uncurry c))
    (hj : Measurable j) (hjn : ∀ k, 0 ≤ j k)
    (hmap : ∀ k, ENNReal.ofReal (j k) • dn.map (c k) = dn)
    (g : G × N → E) (hi : Integrable (fun p => periodize Γ f p.1 • g p) (dg.prod dn)) :
    let μ := ((Measure.count : Measure Γ).prod dn).prod (dg.withDensity (fun k => ENNReal.ofReal (f k)))
    let F := fun p : (Γ × N) × G => j p.2 • g ((p.1.1 : G) * p.2, c p.2 p.1.2)
    Integrable F μ ∧
      (∫ p, periodize Γ f p.1 • g p ∂dg.prod dn) = ∫ p, F p ∂μ := by
  let μ := ((Measure.count : Measure Γ).prod dn).prod (dg.withDensity (fun k => ENNReal.ofReal (f k)))
  let P (p : (Γ × N) × G) := ((p.1.1 : G) * p.2, c p.2 p.1.2)
  have hP : Measurable P :=
    ((measurable_subtype_coe.comp measurable_fst.fst).mul measurable_snd).prodMk
      (hc.comp (measurable_snd.prodMk measurable_fst.snd))
  let d (p : G × N) := periodize Γ f p.1
  have hd : Measurable d := (continuous_periodize hΓ hf hk).measurable.comp measurable_fst
  have he := torus_push dg dn hΓ hf hk hn hc hj.ennreal_ofReal hmap
  have hm : Measurable (fun p : (Γ × N) × G => j p.2) := hj.comp measurable_snd
  exact torus_transfer_density (μ := μ) (ν := dg.prod dn) (P := P) (d := d) (j := fun p => j p.2) hP hd (fun p => periodize_nonneg Γ hn p.1)
    hm (fun p => hjn p.2) he g hi

end Manin
