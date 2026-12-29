import HilbertHarmonicAxisNormalize
import HilbertHarmonicStripSeries

/-! §30, lines 7022–7035. Restriction of level vectors to the rational
upper component is faithful under a density form of the adelic
decomposition. The density condition does not refer to the vector. -/
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  finitePGLHaar_isHaar
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
local notation "P" => FinitePlace ℚ
local notation "G" => TraceGroup ℚ
local notation "q" => leftProjection (MonoidHom.range (diagonalPGL ℚ))

variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "Q" => TraceQuotient ℚ
local notation "Γ₀" => MonoidHom.range (diagonalPGL ℚ)

/-- Density of the image of the product of upper representatives, rotations
and the given finite level in the rational adelic quotient. -/
def harmonicComponentDense (N : Ideal (𝓞 ℚ)) : Prop :=
  Dense {y : Q | ∃ (z : ℂ) (_ : 0 < z.im) (j : InfinitePlace ℚ) (θ : ℝ)
      (a : FinitePGL ℚ), a ∈ KLLevelSet N ∧
    y = q (harmonicRealLift (z-Complex.I) *
      (1,Pi.mulSingle j (realClass (klRotation θ))) * (a,1))}

theorem harmonic_component_zero (n : ℕ) (N : Ideal (𝓞 ℚ))
    (cover : harmonicComponentDense N) (φ : Q → ℂ) (hc : Continuous φ)
    (arch : harmonicArchPoint (fun _ => 2*n+1) φ)
    (lev : ∀ a ∈ KLLevelSet N, ∀ y, φ (quotientRight Γ₀ (a,1) y) = φ y)
    (hz : ∀ z : ℂ, 0 < z.im → harmonicUpperAxis n φ z = 0) : φ = 0 := by
  funext y
  change y ∈ {x : Q | φ x = 0}
  refine closure_minimal ?_ (isClosed_eq hc continuous_const) (cover y)
  rintro _ ⟨z,hz',j,θ,a,ha,rfl⟩
  have h : φ (q (harmonicRealLift (z-Complex.I))) = 0 := by
    by_contra h
    exact harmonic_upper_eval_ne n φ z hz' h (hz z hz')
  change φ _ = 0
  rw [← quotientRight_project,lev a ha,← quotientRight_project,
    (arch j _).1 θ,h,mul_zero]

theorem harmonic_component_eval (n : ℕ) (N : Ideal (𝓞 ℚ)) (hn : N ≠ 0)
    (cover : harmonicComponentDense N)
    (v : KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) N) (hv : v ≠ 0)
    (φ : Q → ℂ) (hc : Continuous φ)
    (rep : ⇑v.val =ᵐ[traceVolume (finitePGLHaar ℚ) ν] φ) :
    ∃ z : ℂ, 0 < z.im ∧ harmonicUpperAxis n φ z ≠ 0 := by
  let w : harmonicFiniteSmooth ν (fun _ => 2*n+1) :=
    ⟨v.val,harmonic_level_incl ν (fun _ => 2*n+1) N hn v.property⟩
  have he : ⇑(harmonicRealization ν (fun _ => 2*n+1) w) = φ :=
    Measure.eq_of_ae_eq ((harmonic_realization_ae ν (fun _ => 2*n+1) w).symm.trans rep)
      (harmonicRealization ν (fun _ => 2*n+1) w).continuous hc
  by_contra! hz
  have h : φ = 0 := by
    refine harmonic_component_zero n N cover φ hc ?_ ?_ hz
    · rw [← he]
      exact harmonic_realization_point ν (fun _ => 2*n+1) w
    · rw [← he]
      exact (harmonic_realization_level ν (fun _ => 2*n+1) N w).mp v.property
  apply hv
  apply Subtype.ext
  apply Lp.ext
  rw [h] at rep
  exact rep.trans (Lp.coeFn_zero ℂ 2 (traceVolume (finitePGLHaar ℚ) ν)).symm

end QuadraticTwists.Hilbert.Hecke
