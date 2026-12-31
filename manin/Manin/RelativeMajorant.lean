import Manin.RelativeFubini
import Manin.Majorant

/-! Conclusion in (S). The absolute majorant in Proposition 8.4 at
the constant test gives the box bound for the mixed measure. -/
namespace Manin
open MeasureTheory Filter
open scoped ENNReal

variable {K N W : Type*} [Group K] [MeasurableSpace K] {Γ : Subgroup K}
    [Countable Γ] [MeasurableSingletonClass Γ] [MeasurableSpace N] {dn : Measure N} [SFinite dn]
    [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W] [ProperSpace W]
    {H : Γ × N → ℝ} {u : Γ × N → W} {ν : Measure (Γ × N)} {l : Filter W}

theorem relative_boxes
    (hν : ν = ((Measure.count : Measure Γ).prod dn).withDensity (fun z => ENNReal.ofReal (H z)))
    (hH : Measurable H) (hH₀ : ∀ z, 0 ≤ H z) (hu : Measurable u)
    (ht : ∀ ψ : W → ℝ, Continuous ψ → HasCompactSupport ψ → (∀ w, 0 ≤ ψ w) →
      ∃ J, TorusPartial Γ dn (fun t z => (H z : ℂ) * (ψ (u z - t) : ℂ)) l J) :
    VolumeBoxBound ν u := by
  apply volumeBoxBound_of_majorants hu
  intro ψ hc hk hn
  obtain ⟨J,h⟩ := ht ψ hc hk hn
  have hm (t : W) : Measurable (fun z => (H z : ℂ) * (ψ (u z - t) : ℂ)) :=
    (Complex.continuous_ofReal.measurable.comp hH).mul
      ((Complex.continuous_ofReal.comp hc).measurable.comp (((continuous_id.sub (continuous_const (y := t))).measurable).comp hu))
  obtain ⟨C,hC⟩ := (relative_fubini hm h).1
  refine ⟨C,fun t => ?_⟩
  obtain ⟨hi,hb,_⟩ := hC t
  have hf : ∀ᵐ z ∂(Measure.count : Measure Γ).prod dn, ENNReal.ofReal (H z) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  subst ν
  constructor
  · rw [integrable_withDensity_iff_integrable_smul' hH.ennreal_ofReal hf]
    simpa only [← Complex.ofReal_mul,Complex.ofReal_re,ENNReal.toReal_ofReal (hH₀ _),
      smul_eq_mul] using hi.re
  · rw [integral_withDensity_eq_integral_toReal_smul hH.ennreal_ofReal hf]
    simpa only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hH₀ _),
      Real.norm_of_nonneg (hn _),ENNReal.toReal_ofReal (hH₀ _),smul_eq_mul] using hb

end Manin
