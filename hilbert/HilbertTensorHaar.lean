import HilbertFixedTensor
import HilbertPlaceLevel
import Mathlib.MeasureTheory.Integral.Pi

/-! §24. Integrating a local matrix coefficient against a smooth test.
We also verify σ-finiteness for the genuine projective group at every
exceptional place, and the finite product formula including S empty. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
local notation "ip" => inner (𝕜:=ℂ)

section Place
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
attribute [local instance] localMeas localBorel localProper hHaar
local notation "K" => fieldAt w
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

theorem trace_sigma_finite {τ : fieldAt w → ℂ} {d : ℕ} (T : TracePlace w τ d) :
    SigmaFinite T.D.μ := by
  letI : LocallyCompactSpace M₂ :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → K))
  letI : SecondCountableTopology M₂ :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → K))
  have ho : IsOpen {m : M₂ | m.det ≠ 0} :=
    isOpen_ne_fun (continuous_id' (X:=M₂)).matrix_det continuous_const
  letI : LocallyCompactSpace (InvertibleAt w) := ho.locallyCompactSpace
  letI : SecondCountableTopology (InvertibleAt w) :=
    inferInstanceAs (SecondCountableTopology ↥{m : M₂ | m.det ≠ 0})
  letI : SigmaCompactSpace (InvertibleAt w) := sigmaCompactSpace_of_locallyCompact_secondCountable
  have hc : Continuous (T.H.e ∘ projAt w) :=
    T.homeo.continuous.comp (show Continuous (projAt w) from continuous_coinduced_rng)
  have hs : Function.Surjective (T.H.e ∘ projAt w) :=
    T.H.e.surjective.comp Quotient.mk_surjective
  letI : SigmaCompactSpace T.D.G := isSigmaCompact_univ_iff.mp (by
    rw [← Set.range_eq_univ.mpr hs]
    exact isSigmaCompact_range hc)
  let s : T.D.μ.FiniteSpanningSetsIn {A | IsCompact A} :=
    { set := compactCovering T.D.G
      set_mem := isCompact_compactCovering T.D.G
      finite := fun n => (isCompact_compactCovering T.D.G n).measure_lt_top
      spanning := iUnion_compactCovering T.D.G }
  exact s.sigmaFinite

end Place

theorem fixed_integral (D : TestDual) (h : ∀ σ, D.X σ) (B : SpectralTest D h)
    (L : Subgroup D.G) (σ : D.Ω) (hh : h σ ∈ invariantSpace D L σ)
    (u v : invariantSpace D L σ) :
    let f := fun g => B.f g * ip u.val (D.ρ σ g v.val)
    Integrable f D.μ ∧ (∫ g, f g ∂D.μ) = ip u.val (fixedTest D h B L σ hh v).val := by
  have hv := smooth_integrable D B.smooth σ v.val
  have hi := Integrable.const_inner (𝕜:=ℂ) u.val hv
  have he := integral_inner (𝕜:=ℂ) hv u.val
  simp only [inner_smul_right] at hi he
  exact ⟨hi,he⟩

variable {W : Type} [Fintype W] (D : W → TestDual)
  (h : ∀ w σ, (D w).X σ) (B : ∀ w, SpectralTest (D w) (h w))
  (L : ∀ w, Subgroup (D w).G) (σ : ∀ w, (D w).Ω)

abbrev localPoints := ∀ w, (D w).G
def tensorHaar : Measure (localPoints D) := Measure.pi fun w => (D w).μ

theorem tensor_coefficients [∀ w, SigmaFinite (D w).μ]
    (hh : ∀ w, h w (σ w) ∈ invariantSpace (D w) (L w) (σ w))
    (u v : ∀ w, invariantSpace (D w) (L w) (σ w)) :
    let f := fun g : localPoints D =>
      ∏ w, (B w).f (g w) * ip (u w).val ((D w).ρ (σ w) (g w) (v w).val)
    Integrable f (tensorHaar D) ∧ (∫ g, f g ∂tensorHaar D) =
      ∏ w, ip (u w).val (fixedTest (D w) (h w) (B w) (L w) (σ w) (hh w) (v w)).val := by
  letI : ∀ w, MeasureSpace (D w).G := fun w => ⟨(D w).μ⟩
  letI : ∀ w, SigmaFinite (volume : Measure (D w).G) :=
    fun w => inferInstanceAs (SigmaFinite (D w).μ)
  let f := fun w (g : (D w).G) => (B w).f g * ip (u w).val ((D w).ρ (σ w) g (v w).val)
  have he (w) := fixed_integral (D w) (h w) (B w) (L w) (σ w) (hh w) (u w) (v w)
  exact ⟨Integrable.fintype_prod_dep (f:=f) (fun w => (he w).1),
    (integral_fintype_prod_eq_prod W f).trans (prod_congr rfl fun w _ => (he w).2)⟩

end QuadraticTwists.Hilbert.Hecke
