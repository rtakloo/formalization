import HilbertHarmonicSphericalMass
import HilbertLevelAction
import HilbertDiagonalShell
import HilbertSphericalScalar

/-! §30, lines 7008–7014. Local inversion on the actual determinant
shell. Only the scalar on compact-fixed vectors (Knightly–Li,
Proposition 4.4) is needed. The range inclusion and trace on the
full dual follow from left invariance and the conductor dimensions. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory LinearMap
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
set_option maxHeartbeats 1400000

theorem harmonic_fixed_trace {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (T : X →ₗ[ℂ] X) (V : Submodule ℂ X) [FiniteDimensional ℂ V]
    (hr : range T ≤ V) (a : ℂ) (ha : ∀ x ∈ V, T x = a • x) :
    Module.Finite ℂ (range T) ∧ imageTrace T = a * (Module.finrank ℂ V : ℂ) := by
  let f := Submodule.inclusion hr
  let g := T.rangeRestrict.comp V.subtype
  letI : Module.Finite ℂ (range T) :=
    FiniteDimensional.of_injective f (Submodule.inclusion_injective hr)
  have e : f.comp g = a • (LinearMap.id : V →ₗ[ℂ] V) := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (ha x x.property)
  refine ⟨inferInstance,?_⟩
  change trace ℂ _ (g.comp f) = _
  rw [trace_comp_comm',e,map_smul,trace_id,smul_eq_mul]

variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)

theorem harmonic_shell_identity (r : ℕ) :
    pglShell w r 1 = (↑(if Even r then q^(-(r:ℝ)/2) else 0 : ℝ) : ℂ) := by
  have he : upperAt w 1 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperAt,Matrix.one_apply]
  have h : integralMatrix w 1 r ↔ Even r := by
    rw [← he,diagonal_shell]
    constructor
    · rintro ⟨i,rfl,_⟩
      exact ⟨i,two_mul i⟩
    rintro ⟨i,hi⟩
    exact ⟨i,hi.trans (two_mul i).symm,by rw [norm_zero]; positivity⟩
  have e := shell_class w r 1
  rw [map_one,Units.val_one,sphericalMatrix,h] at e
  rw [e]
  split <;> simp [shellWeight]

variable {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d) (D : MixedFamily w L)

def harmonicShell (r : ℕ) := pglShell w r ∘ (originalEquiv w L).symm

theorem harmonic_shell_regular (r : ℕ) :
    SmoothTest L.D (harmonicShell w L r) := by
  exact ⟨((pglShell_invariant w r).locallyConstant (integralPGL_open w)).comp_continuous
    (originalEquiv w L).symm.continuous,
    (pgl_shell_regular w r).2.comp_homeomorph (originalEquiv w L).symm.toHomeomorph⟩

theorem harmonic_shell_range (r : ℕ) (σ : L.D.Ω) :
    range (testAction L.D.μ (L.D.ρ σ) (harmonicShell w L r)
      (smooth_integrable L.D (harmonic_shell_regular w L r) σ)) ≤
    invariantSpace L.D (D.family.levels 0) σ := by
  rintro _ ⟨v,rfl⟩ k hk
  have hk' : (originalEquiv w L).symm k ∈ integralPGL (fieldAt w) := by
    change (originalEquiv w L).symm k ∈ unitAt w
    rw [← original_level w L D.family,Set.mem_preimage,ContinuousMulEquiv.apply_symm_apply]
    exact hk
  let f := fun g => harmonicShell w L r g • L.D.ρ σ g v
  have e (g) : L.D.ρ σ k (f g) = f (k*g) := by
    have hf : harmonicShell w L r (k*g) = harmonicShell w L r g := by
      simp only [harmonicShell,Function.comp_apply,map_mul]
      simpa using pglShell_invariant w r _ hk' 1 (Subgroup.one_mem _) ((originalEquiv w L).symm g)
    simp only [f,hf,map_smul,L.D.rep]
  change L.D.ρ σ k (∫ g, f g ∂L.D.μ) = ∫ g, f g ∂L.D.μ
  rw [← (L.D.ρ σ k).integral_comp_comm]
  simp_rw [e]
  rw [integral_mul_left_eq_self]

theorem harmonic_spherical_moments (mass : L.D.μ (D.family.levels 0) = 1)
    (x : L.D.Ω → ℝ) (r : ℕ)
    (kl : ∀ σ, ∀ v ∈ invariantSpace L.D (D.family.levels 0) σ,
      (∫ g, harmonicShell w L r g • L.D.ρ σ g v ∂L.D.μ) = (Typical.U r (x σ):ℂ) • v) :
    let S := {σ | (D.label σ).1 = 0}
    IntegrableOn (fun σ => Typical.U r (x σ)) S L.pl ∧
    (∫ σ in S, Typical.U r (x σ) ∂L.pl) = if Even r then q^(-(r:ℝ)/2) else 0 := by
  intro S
  let f := fun σ => Typical.U r (x σ)
  let T := fun σ => testAction L.D.μ (L.D.ρ σ) (harmonicShell w L r)
    (smooth_integrable L.D (harmonic_shell_regular w L r) σ)
  have ht (σ) : Module.Finite ℂ (range (T σ)) ∧ imageTrace (T σ) = (↑(S.indicator f σ : ℝ) : ℂ) := by
    letI := D.family.finite 0 σ
    obtain ⟨h,e⟩ := harmonic_fixed_trace (T σ) _ (harmonic_shell_range w L D r σ) _ (kl σ)
    refine ⟨h,?_⟩
    rw [e,D.family.dim]
    by_cases hs : σ ∈ S
    · rw [Set.indicator_of_mem hs]
      change (D.label σ).1 = 0 at hs
      simp [hs,f]
    rw [Set.indicator_of_not_mem hs]
    change ¬(D.label σ).1 = 0 at hs
    rw [show 0+1-(D.label σ).1 = 0 by omega]
    simp
  obtain ⟨hi,he⟩ := L.hp _ (harmonic_shell_regular w L r) (fun σ => (ht σ).1)
  have hm : NullMeasurableSet S L.pl := (harmonic_spherical_mass w L D mass).2.1
  have ht' := indicator_ae_eq_of_ae_eq_set (f:=f) hm.toMeasurable_ae_eq
  have hi' : Integrable (S.indicator f) L.pl := by
    have h := hi.congr (Filter.Eventually.of_forall fun σ => (ht σ).2)
    simpa using h.re
  change harmonicShell w L r 1 = ∫ σ, imageTrace (T σ) ∂L.pl at he
  rw [harmonicShell,Function.comp_apply,map_one,harmonic_shell_identity,
    integral_congr_ae (Filter.Eventually.of_forall fun σ => (ht σ).2),
    integral_complex_ofReal] at he
  have hm' := measurableSet_toMeasurable L.pl S
  constructor
  · unfold IntegrableOn
    rw [Measure.restrict_congr_set hm.toMeasurable_ae_eq.symm]
    exact (integrable_indicator_iff hm').mp (hi'.congr ht'.symm)
  rw [setIntegral_congr_set hm.toMeasurable_ae_eq.symm,← integral_indicator hm',
    integral_congr_ae ht']
  exact Complex.ofReal_injective he.symm

end QuadraticTwists.Hilbert.Hecke
