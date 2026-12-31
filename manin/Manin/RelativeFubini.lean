import Manin.TorusPartial

/-! Conclusion in case (S). Reassemble an absolutely convergent sum
of integrals as one integral against counting measure times Haar measure.
The same equality for norms preserves the uniform bound. -/

namespace Manin

open MeasureTheory Filter Topology

variable {N : Type*} [MeasurableSpace N] {dn : Measure N} [SFinite dn]

theorem relative_count_integral {Γ E : Type*} [MeasurableSpace Γ]
    [MeasurableSingletonClass Γ] [Countable Γ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {g : Γ × N → E} (hg : Measurable g)
    (hi : ∀ γ, Integrable (fun n => g (γ,n)) dn)
    (hs : Summable (fun γ => ∫ n, ‖g (γ,n)‖ ∂dn)) :
    Integrable g ((Measure.count : Measure Γ).prod dn) ∧
      (∫ p, g p ∂(Measure.count : Measure Γ).prod dn) = (∑' γ, ∫ n, g (γ,n) ∂dn) ∧
      (∫ p, ‖g p‖ ∂(Measure.count : Measure Γ).prod dn) = (∑' γ, ∫ n, ‖g (γ,n)‖ ∂dn) := by
  have h : Integrable g ((Measure.count : Measure Γ).prod dn) :=
    (integrable_prod_iff hg.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall hi,integrable_count_iff.mpr hs.norm⟩
  exact ⟨h,(torus_count_unfold h).2.2,(torus_count_unfold h.norm).2.2⟩

theorem relative_fubini {K V : Type*} [Group K] [MeasurableSpace K]
    {Γ : Subgroup K} [Countable Γ] [MeasurableSingletonClass Γ]
    {g : V → Γ × N → ℂ} {l : Filter V} {J : ℂ}
    (hg : ∀ t, Measurable (g t)) (h : TorusPartial Γ dn g l J) :
    (∃ C : ℝ, ∀ t, Integrable (g t) ((Measure.count : Measure Γ).prod dn) ∧
      (∫ p, ‖g t p‖ ∂(Measure.count : Measure Γ).prod dn) ≤ C ∧
      (∫ p, g t p ∂(Measure.count : Measure Γ).prod dn) = (∑' γ, ∫ n, g t (γ,n) ∂dn)) ∧
    Tendsto (fun t => ∫ p, g t p ∂(Measure.count : Measure Γ).prod dn) l (𝓝 J) := by
  obtain ⟨⟨C,hC⟩,hl⟩ := h
  have hall (t : V) : Integrable (g t) ((Measure.count : Measure Γ).prod dn) ∧
      (∫ p, ‖g t p‖ ∂(Measure.count : Measure Γ).prod dn) ≤ C ∧
      (∫ p, g t p ∂(Measure.count : Measure Γ).prod dn) = (∑' γ, ∫ n, g t (γ,n) ∂dn) := by
    obtain ⟨hi,hs,hb,_⟩ := hC t
    obtain ⟨hi',he,hn⟩ := relative_count_integral (hg t) hi hs
    exact ⟨hi',hn.le.trans hb,he⟩
  exact ⟨⟨C,hall⟩, hl.congr' (Eventually.of_forall fun t => (hall t).2.2.symm)⟩

end Manin
