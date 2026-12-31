import Manin.TorusTransfer

/-! Proposition 8.4. Transfer a test against the inverse height density.
The density enters once, at the translated point in the product coordinates. -/

namespace Manin

open MeasureTheory Filter

variable {G N E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G] [WeaklyLocallyCompactSpace G]
    [MeasurableSpace N] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem torus_weighted_transfer (dg : Measure G) (dn : Measure N)
    [SFinite dg] [SFinite dn] [dg.IsMulLeftInvariant]
    {Γ : Subgroup G} [Countable Γ] [DiscreteTopology Γ] [MeasurableSingletonClass Γ]
    (hΓ : IsClosed (Γ : Set G))
    {f : G → ℝ} (hf : Continuous f) (hk : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x)
    {c : G → N → N} {j : G → ℝ} (hc : Measurable (Function.uncurry c))
    (hj : Measurable j) (hjn : ∀ k, 0 ≤ j k)
    (hmap : ∀ k, ENNReal.ofReal (j k) • dn.map (c k) = dn)
    {ν : Measure (G × N)} {w : G × N → ℝ} (hw : Measurable w) (hwn : ∀ p, 0 ≤ w p)
    (hν : ν = (dg.prod dn).withDensity (fun p => ENNReal.ofReal (w p)))
    (g : G × N → E) (hi : Integrable (fun p => periodize Γ f p.1 • g p) ν) :
    let μ := ((Measure.count : Measure Γ).prod dn).prod (bumpMeasure dg f)
    let F := fun p : (Γ × N) × G =>
      (j p.2 * w ((p.1.1 : G) * p.2, c p.2 p.1.2)) • g ((p.1.1 : G) * p.2, c p.2 p.1.2)
    Integrable F μ ∧ (∫ p, periodize Γ f p.1 • g p ∂ν) = ∫ p, F p ∂μ := by
  let W (p : G × N) := w p • g p
  have hw' : ∀ᵐ p ∂dg.prod dn, ENNReal.ofReal (w p) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he (p : G × N) : w p • (periodize Γ f p.1 • g p) = periodize Γ f p.1 • W p :=
    smul_comm (w p) (periodize Γ f p.1) (g p)
  have hi' : Integrable (fun p => periodize Γ f p.1 • W p) (dg.prod dn) := by
    rw [hν, integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal hw'] at hi
    simp_rw [ENNReal.toReal_ofReal (hwn _), he] at hi
    exact hi
  have hl : (∫ p, periodize Γ f p.1 • g p ∂ν) =
      ∫ p, periodize Γ f p.1 • W p ∂dg.prod dn := by
    rw [hν, integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal hw']
    simp_rw [ENNReal.toReal_ofReal (hwn _), he]
  have ht := torus_transfer dg dn hΓ hf hk hn hc hj hjn hmap W hi'
  dsimp only [bumpMeasure]
  rw [hl]
  simp only [mul_smul]
  exact ht

end Manin
