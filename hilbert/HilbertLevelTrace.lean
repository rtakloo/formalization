import HilbertCompactLevel
import HilbertSpectralTest

/-! §23. The conductor bound by integration of the level projector.
Schmidt, Theorem 1.2.1(ii), gives the fixed dimensions. Plancherel
inversion at the identity (De la Mora, Theorem 1) gives their exact
integral, including at level zero. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory LinearMap

theorem image_idempotent_trace {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (A : X →ₗ[ℂ] X) [FiniteDimensional ℂ (range A)] (he : IsIdempotentElem A) :
    imageTrace A = (Module.finrank ℂ (range A) : ℂ) := by
  have e : A.rangeRestrict.comp (range A).subtype = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨v,⟨u,rfl⟩⟩
    apply Subtype.ext
    exact congrArg (fun B : Module.End ℂ X => B u) he
  rw [imageTrace,e,trace_id]

variable (D : TestDual) [MeasurableSpace D.Ω] (pl : Measure D.Ω)
  (hp : PlancherelLaw D pl) (L : Subgroup D.G)
  (ho : IsOpen (L : Set D.G)) (hc : IsCompact (L : Set D.G))
  (hv : 0 < D.μ.real L)

omit [MeasurableSpace D.Ω] in
include hv in
theorem normalized_level_trace (σ : D.Ω)
    (hfin : FiniteDimensional ℂ (invariantSpace D L σ)) :
    let T := testAction D.μ (D.ρ σ) (normalizedLevelTest D L)
      (smooth_integrable D (compact_level_smooth D L ho hc) σ)
    Module.Finite ℂ (range T) ∧
      imageTrace T = (Module.finrank ℂ (invariantSpace D L σ) : ℂ) := by
  intro T
  have e : T = levelAverage D L hc σ := by
    ext v
    exact compact_level_action D _ hc σ v
  have hr : range T = invariantSpace D L σ := e ▸ level_range D L hc hv σ
  have hi : IsIdempotentElem T := by
    rw [e]
    unfold IsIdempotentElem
    ext v
    exact level_id D L hc hv σ _ (level_mem D L hc σ v)
  haveI : FiniteDimensional ℂ (range T) := by rw [hr]; exact hfin
  exact ⟨inferInstance,(image_idempotent_trace T hi).trans (by rw [hr])⟩

include hp ho hc hv in
theorem level_trace (c : D.Ω → ℕ) (r : ℕ)
    (hfin : ∀ σ, FiniteDimensional ℂ (invariantSpace D L σ))
    (hdim : ∀ σ, Module.finrank ℂ (invariantSpace D L σ) = r+1-c σ) :
    Integrable (fun σ => ((r+1-c σ : ℕ):ℝ)) pl ∧
      (D.μ.real L)⁻¹ = ∫ σ, ((r+1-c σ : ℕ):ℝ) ∂pl := by
  have ht (σ) := normalized_level_trace D L ho hc hv σ (hfin σ)
  obtain ⟨hi,he⟩ := hp _ (compact_level_smooth D L ho hc) (fun σ => (ht σ).1)
  have h1 : normalizedLevelTest D L 1 = (((D.μ.real L)⁻¹:ℝ):ℂ) :=
    Set.indicator_of_mem L.one_mem _
  simp only [fun σ => (ht σ).2,hdim,h1] at hi he
  refine ⟨by simpa using hi.re,?_⟩
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa using he

end QuadraticTwists.Hilbert.Hecke
