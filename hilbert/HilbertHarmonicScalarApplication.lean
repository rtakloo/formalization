import HilbertHarmonicProjectiveScalar
import HilbertHarmonicKirillovPowers

/-! §23, v1 lines 5336–5349. The two scalar cells of the original
exceptional test. The Fourier values do not depend on the choice
of conductor-zero character or the construction of the Haar measures. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter
open scoped Classical ENNReal InnerProductSpace
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel mixedUnitCountable
  projMeas projBorel localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "G" => LocalPGL K
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "d₀" => localExponent (differentIdeal ℤ (𝓞 F)) w
local notation "μ₀" => localHaar w.maximalIdeal
local notation "ν₀" => Exists.choose (mixed_local_haar_exists w)
local notation "C" => harmonicScalarCell w
local notation "N" => fun b : K => localClass (axisUnit b)
local notation "Z₀" => (((1-q⁻¹)⁻¹:ℝ):ℂ)

theorem harmonic_scalar_measures (μ : Measure K) [μ.IsAddHaarMeasure]
    (ν : Measure Kˣ) [ν.IsHaarMeasure]
    (hm : μ (Metric.closedBall (0:K) 1) = 1)
    (hn : ν (Units.val ⁻¹' unitShell w) = 1) :
    μ = μ₀ ∧ ν = ν₀ := by
  constructor
  · have h := Measure.addHaarMeasure_unique μ (unitWindow w.maximalIdeal)
    have he : μ (unitWindow w.maximalIdeal : Set K) = 1 := hm
    rw [he,one_smul] at h
    exact h
  letI : LocallyCompactSpace Kˣ :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := K)).locallyCompactSpace
  letI : (ν₀).IsHaarMeasure := (mixed_local_haar_exists w).choose_spec.1
  have h := Measure.isMulLeftInvariant_eq_smul ν ν₀
  have h₀ : (ν₀) (Units.val ⁻¹' unitShell w) = 1 := (mixed_local_haar_exists w).choose_spec.2
  rw [h,Measure.smul_apply,h₀] at hn
  have hc : Measure.haarScalarFactor ν ν₀ = 1 := by
    apply ENNReal.coe_injective
    change (Measure.haarScalarFactor ν ν₀ : ℝ≥0∞) * 1 = 1 at hn
    simpa using hn
  rw [h,hc,one_smul]

/-- Multiplying by a different primitive character preserves absolute
integrability even before the order of integration is changed. -/
theorem harmonic_scalar_phase {X : Type} [MeasurableSpace X] {ρ : Measure X}
    {ψ φ : K → ℂ} (hψ : BallConductor (F:=F) w ψ 0) (hφ : BallConductor (F:=F) w φ 0)
    (b : X → K) (hb : Measurable b) (f : X → ℂ)
    (hi : Integrable (fun x => ψ (b x) * f x) ρ) :
    Integrable (fun x => φ (b x) * f x) ρ := by
  obtain ⟨cψ,nψ⟩ := conductor_character w hψ
  obtain ⟨cφ,nφ⟩ := conductor_character w hφ
  have hm : Measurable (fun x => φ (b x) * ψ (-b x)) :=
    (cφ.measurable.comp hb).mul (cψ.measurable.comp hb.neg)
  refine (hi.bdd_mul hm.aestronglyMeasurable ⟨1,fun x => ?_⟩).congr
    (Eventually.of_forall fun x => ?_)
  · simp only [norm_mul,nφ,nψ,one_mul,le_refl]
  change φ (b x) * ψ (-b x) * (ψ (b x) * f x) = _
  rw [mul_assoc,← mul_assoc (ψ (-b x)),← hψ.add,neg_add_cancel,
    hψ.trivial 0 (by simp),one_mul]

section Local
variable (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (A : MixedFamily w L) (B : SpectralTest L.D L.h)
local notation "f₀" => harmonicScalarTest w L B
local notation "L₁" => replaceTest w L B

include A in
/-- The torus integral at each fixed unipotent coordinate is a
cell-dependent scalar times the universal unit-shell transform. -/
theorem harmonic_scalar_profile (hν : L.P.ν = harmonicPushedHaar w)
    (d : Bool) (b : K) :
    Integrable (fun y => f₀ (C d y * N b)) ν₀ ∧
    (∫ y, f₀ (C d y * N b) ∂ν₀) =
      (∫ y, f₀ (C d y) ∂ν₀) * unitAverage w L.ψ (-b) := by
  let r : Option K := cond d (some 0) none
  let g := fun y : K => mixedOriginal w L₁ (mixedMatrix y⁻¹ r b)
  obtain ⟨hid,_,_,hw,_⟩ := harmonic_projective_scalar w L A B hν
  have hg : Integrable g L.P.ν ∧ (∫ y, g y ∂L.P.ν) =
      (∫ y, f₀ (C d y) ∂ν₀) * unitAverage w L.ψ (-b) := by
    unfold g r
    cases d
    · rw [hid,show f₀ 1 = B.f 1 by rw [harmonicScalarTest,map_one]]
      exact mixed_identity_direct w L₁ b
    rw [hw]
    exact mixed_weyl_direct w L₁ A.family A.unram b
  have hp : MeasurePreserving (Units.val : Kˣ → K) ν₀ L.P.ν :=
    ⟨(mixed_unit_embedding K).measurable,hν.symm⟩
  have he : (fun y => f₀ (C d y * N b)) = g ∘ Units.val :=
    funext fun y => (harmonic_scalar_entry w L B d y b).symm
  rw [he]
  exact ⟨(hp.integrable_comp hg.1.aestronglyMeasurable).mpr hg.1,
    (hp.integral_comp (mixed_unit_embedding K) g).trans hg.2⟩

/-- The unipotent and two mixed integrals, together with their
absolute convergence and the Fourier profile at every b. -/
def harmonicScalarFourier (μ : Measure K) (ν : Measure Kˣ) (φ : K → ℂ) (f : G → ℂ) : Prop :=
  Integrable (fun b => φ b * f (N b)) μ ∧
  (∫ b, φ b * f (N b) ∂μ) = Z₀ * f 1 ∧
  ∀ d : Bool, Integrable (fun y => f (C d y)) ν ∧
    (∀ b : K, Integrable (fun y => f (C d y * N b)) ν ∧
      (∫ y, f (C d y * N b) ∂ν) = (∫ y, f (C d y) ∂ν) * unitAverage w φ (-b)) ∧
    Integrable (fun p : Kˣ × K => φ p.2 * f (C d p.1 * N p.2)) (ν.prod μ) ∧
    (∫ y, ∫ b, φ b * f (C d y * N b) ∂μ ∂ν) = Z₀ * ∫ y, f (C d y) ∂ν

include A in
theorem harmonic_scalar_primitive (hν : L.P.ν = harmonicPushedHaar w)
    (φ : K → ℂ) (hφ : BallConductor (F:=F) w φ 0) :
    harmonicScalarFourier w μ₀ ν₀ φ f₀ := by
  letI : (ν₀).IsHaarMeasure := (mixed_local_haar_exists w).choose_spec.1
  letI := mixed_finite_unit_sigma w ν₀
  obtain ⟨_,_,_,_,hi,_,cells⟩ := harmonic_projective_scalar w L A B hν
  have hψ := place_normalized_character w L (mixed_trace_exact w)
  have cont := (conductor_character w hφ).1
  have av (u : K) : unitAverage w L.ψ u = unitAverage w φ u := by
    unfold unitAverage
    rw [shell_fourier w hψ (conductor_character w hψ).1,shell_fourier w hφ cont]
  refine ⟨harmonic_scalar_phase w hψ hφ id measurable_id (fun b => f₀ (N b)) hi,?_,?_⟩
  · have he (b : K) : f₀ (N b) = f₀ 1 * unitAverage w φ (-b) := by
      rw [harmonic_scalar_unipotent,← av,show f₀ 1 = B.f 1 by rw [harmonicScalarTest,map_one]]
      exact mixed_identity_unip w L₁ b
    simp_rw [he]
    exact mixed_fourier w φ hφ cont _
  intro d
  have prof (b : K) : Integrable (fun y => f₀ (C d y * N b)) ν₀ ∧
      (∫ y, f₀ (C d y * N b) ∂ν₀) = (∫ y, f₀ (C d y) ∂ν₀) * unitAverage w φ (-b) := by
    rw [← av]
    exact harmonic_scalar_profile w L A B hν d b
  have hj := harmonic_scalar_phase w hψ hφ (fun p : Kˣ × K => p.2) measurable_snd
    (fun p => f₀ (C d p.1 * N p.2)) (cells d).2.1
  refine ⟨(cells d).1,prof,hj,?_⟩
  rw [← integral_prod _ hj,integral_prod_symm _ hj]
  simp_rw [integral_const_mul,fun b => (prof b).2]
  exact mixed_fourier w φ hφ cont _

end Local

/-- The unconjugated factor at an exceptional place uses the supplied
rank-one test. Its scalar identities hold for every generator of the
inverse different, including its negative. -/
theorem harmonic_scalar_application (E : Finset (FinitePlace F))
    (Y : ∀ v ∈ E, HarmonicKirillovData v)
    (B : ∀ v h, SpectralTest (harmonicKirillovPlace v (Y v h)).D
      (harmonicKirillovPlace v (Y v h)).h)
    (hw : w ∈ E) (A : MixedFamily w (harmonicKirillovPlace w (Y w hw)))
    (μ : Measure K) [μ.IsAddHaarMeasure] (ν : Measure Kˣ) [ν.IsHaarMeasure]
    (hm : μ (Metric.closedBall (0:K) 1) = 1)
    (hn : ν (Units.val ⁻¹' unitShell w) = 1) :
    let L := harmonicKirillovPlace w (Y w hw)
    let T := B w hw
    let f := (originalTests E mixedTraceChar (fun v h =>
      replaceTest v (harmonicKirillovPlace v (Y v h)) (B v h))).test w ∘ (pglAtHomeo w).symm
    (∀ g : G, f g = T.f g) ∧
    (∀ i v, Integrable (fun g : G => f g • L.D.ρ i g v) (localPGLHaar w) ∧
      (∫ g : G, f g • L.D.ρ i g v ∂localPGLHaar w) =
      (T.A i : ℂ) • (⟪L.h i,v⟫_ℂ • L.h i)) ∧
    Integrable (fun i => (T.A i : ℂ)) L.pl ∧
    (∫ y, f (C false y) ∂ν) = f 1 ∧
    f 1 = (∫ i, (T.A i : ℂ) ∂L.pl) ∧
    Integrable (fun i => (T.A i : ℂ) * (labelSign (A.label i).2 : ℂ)) L.pl ∧
    (∫ y, f (C true y) ∂ν) = (∫ i, (T.A i : ℂ) * (labelSign (A.label i).2 : ℂ) ∂L.pl) ∧
    ∀ Δ : K, ‖Δ‖ = q^d₀ → BallConductor (F:=F) w (fun b => mixedTraceChar w (Δ*b)) 0 ∧
      harmonicScalarFourier w μ ν (fun b => mixedTraceChar w (Δ*b)) f := by
  intro L T f
  have hf : f = harmonicScalarTest w L T := by
    have he : (originalTests E mixedTraceChar (fun v h =>
        replaceTest v (harmonicKirillovPlace v (Y v h)) (B v h))).test w =
        originalAt w (replaceTest w L T) := dif_pos hw
    unfold f
    rw [he]
    rfl
  have hg (g : G) : f g = T.f g := by
    rw [hf,harmonicScalarTest]
    exact congrArg T.f (harmonic_kirillov_original w (Y w hw) g)
  obtain ⟨hμ,hν⟩ := harmonic_scalar_measures w μ ν hm hn
  have push : L.P.ν = harmonicPushedHaar w := rfl
  obtain ⟨hid,ht,hs,hwyl,_⟩ := harmonic_projective_scalar w L A T push
  refine ⟨hg,?_,(spectral_integrable L.D L.h L.pl L.H.unit L.hp T).1,?_⟩
  · intro i v
    simp_rw [hg]
    exact ⟨smooth_integrable L.D T.smooth i v,T.action i v⟩
  rw [hf,hμ,hν]
  refine ⟨hid,ht,hs,hwyl,?_⟩
  intro Δ hΔ
  have prim := normalized_conductor w (mixed_trace_exact w) Δ hΔ
  exact ⟨prim,harmonic_scalar_primitive w L A T push _ prim⟩

end QuadraticTwists.Hilbert.Hecke
