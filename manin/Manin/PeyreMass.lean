import Manin.ArtinFactors
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! Proposition 3.1. Recover the real mass product from the complex product
for the constant test. No ordering of the global places is required. -/

namespace Manin
open MeasureTheory Set Filter Topology IsDedekindDomain
open scoped NumberField NNReal

variable {Ω : Type*} {X : Ω → Type*} [∀ v, MeasurableSpace (X v)] {μ : ∀ v, Measure (X v)}

/-- Real parts of the finite products recover the finite products of the masses. -/
theorem hasProd_peyre_mass_real {b : ℂ}
    (h : HasProd (fun v => ((μ v).real univ : ℂ)) b) :
    HasProd (fun v => (μ v).real univ) b.re := by
  unfold HasProd at h ⊢
  simpa only [Function.comp_def, ← Complex.ofReal_prod, Complex.ofReal_re] using
    (Complex.continuous_re.tendsto b).comp h

/-- Vanishing local masses and a vanishing product are allowed. -/
theorem exists_peyre_mass {b : ℂ}
    (h : HasProd (fun v => ((μ v).real univ : ℂ)) b) :
    ∃ M : ℝ≥0, HasProd (fun v => (μ v).real univ) (M : ℝ) := by
  have hr := hasProd_peyre_mass_real h
  have hn : 0 ≤ b.re :=
    ge_of_tendsto hr (Eventually.of_forall fun s =>
      Finset.prod_nonneg fun v _ => measureReal_nonneg)
  exact ⟨⟨b.re, hn⟩, hr⟩

/-- Absolute summability of the deviations and positive local masses exclude
a zero global mass. This is separate from existence of the product. -/
theorem peyre_mass_positive {M : ℝ≥0}
    (hM : HasProd (fun v => (μ v).real univ) (M : ℝ))
    (hμ : ∀ v, 0 < (μ v).real univ)
    (hs : Summable fun v => ‖(μ v).real univ - 1‖) :
    0 < M := by
  have hlog : Summable fun v => Real.log ((μ v).real univ) := by
    simpa only [add_sub_cancel] using Real.summable_log_one_add_of_summable hs.of_norm
  change 0 < (M : ℝ)
  rw [← hM.tprod_eq, ← Real.rexp_tsum_eq_tprod hμ hlog]
  exact Real.exp_pos _

variable {K : Type} [Field K] [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))}
    {V : ℕ → HeightOneSpectrum (𝓞 K)} {I T : Type*} [Fintype I]
    (F : I → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]

/-- The unweighted local integrals, after Artin normalization, are exactly
the full local masses of Peyre's factors. -/
theorem exists_peyre_mass_of_artin (e : ((↥S ⊕ T) ⊕ ℕ) ≃ Ω)
    {g : (↥S ⊕ T) → ℂ} {f : ℕ → ℂ} {lU lX raw : Ω → ℂ}
    (hX : ∀ s, lX (e s) = lU (e s) * boundaryZeta (V := V) F s)
    (hraw : ∀ s, Sum.elim g f s = (lU (e s))⁻¹ * raw (e s))
    (hw : ∀ v, ((μ v).real univ : ℂ) = (lX v)⁻¹ * raw v)
    (hprod : HasProd (normalizedFactor (V := V) F g f)
      (∏' s, normalizedFactor (V := V) F g f s)) :
    ∃ M : ℝ≥0, HasProd (fun v => (μ v).real univ) (M : ℝ) := by
  have he := normalizedFactor_eq_artin F e (w := fun v => ((μ v).real univ : ℂ)) hX hraw hw
  exact exists_peyre_mass (hasProd_artin_factors F e he hprod)

end Manin
