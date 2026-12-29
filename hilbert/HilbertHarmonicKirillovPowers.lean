import HilbertHarmonicKirillovTests
import HilbertHarmonicShellRecurrence
import HilbertPowerPacket
import HilbertOriginalHaar
/-! §24, lines 5475 and 5487–5493. Transfer the full Knightly–Li
Proposition 4.4 shell action to a good factor by an equivariant isometry.
The factor at degree zero has no spectral parameter constraint of its own,
so its coordinate is matched by the first Kirillov coefficient. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
  projMeas projBorel localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
section Local
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
variable (T : HarmonicKirillovData w)
local notation "L" => harmonicKirillovPlace w T
variable (A : MixedFamily w (harmonicKirillovPlace w T))

theorem harmonic_kirillov_original (g : LocalPGL (fieldAt w)) :
    originalEquiv w L g = g := by
  change pglAtHomeo w ((pglAtHomeo w).symm g) = g
  exact Homeomorph.apply_symm_apply _ _

theorem harmonic_kirillov_level :
    (A.family.levels 0 : Set (L).D.G) = unitAt w := by
  rw [← original_level w L A.family]
  ext g
  rw [Set.mem_preimage,harmonic_kirillov_original]

theorem harmonic_kirillov_mass : (L).D.μ (A.family.levels 0) = 1 := by
  rw [harmonic_kirillov_level]
  exact localPGLHaar_unit w

theorem harmonic_kirillov_shell (r : ℕ) (g : LocalPGL (fieldAt w)) :
    harmonicShell w L r g = pglShell w r g := by
  have he : (originalEquiv w L).symm g = g := by
    apply (originalEquiv w L).injective
    rw [ContinuousMulEquiv.apply_symm_apply,harmonic_kirillov_original]
  rw [harmonicShell,Function.comp_apply,he]

theorem harmonic_shell_pullback {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (r : ℕ) (b : LocalPGL (fieldAt w) → X) (hb : Continuous b) :
    (∫ g, pglShell w r g • b g ∂localPGLHaar w) =
      (shellWeight w r : ℂ) • ∫ y in sphericalSet w r, b (pglAtHomeo w y) ∂sphericalHaar w := by
  letI := (pglAtHomeo w).isEmbedding.secondCountableTopology
  have hc : Continuous (sphericalTest w r) := by
    simpa [pglShell,Function.comp_def] using ((pgl_shell_regular w r).1.comp (pglAtHomeo w).continuous)
  let f := fun y => sphericalTest w r y • b (pglAtHomeo w y)
  have hf : Continuous f := hc.smul (hb.comp (pglAtHomeo w).continuous)
  have hp : (∫ g, pglShell w r g • b g ∂localPGLHaar w) = ∫ y, f y ∂sphericalHaar w := by
    rw [sphericalHaar,integral_map (sphericalHaar_preserving w).measurable.aemeasurable
      hf.aestronglyMeasurable]
    simp [f,pglShell]
  rw [hp,← integral_smul,← integral_indicator (spherical_set_open w r).measurableSet]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    by_cases h : y ∈ sphericalSet w r <;> simp [f,sphericalTest,h]

variable (π : (harmonicKirillovPlace w T).D.Ω)

theorem harmonic_kirillov_satake {x : ℝ} (hs : (A.label π).1 = 0)
    (hb : (A.family.table π).table.b = (x:ℂ) * (Real.sqrt q:ℂ)⁻¹) :
    x = harmonicEigen w L A π ∧ ∃ α β : ℂ, ‖α‖ = 1 ∧ α * β = 1 ∧ α + β = (x:ℂ) := by
  obtain ⟨α,β,ha,hm,hc,he⟩ := (harmonic_satake_coordinate w L A π hs).2
  have hq : 0 < q := by exact_mod_cast zero_lt_one.trans (one_lt_absNorm w.maximalIdeal)
  have hx := mul_right_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'))
    (hb.symm.trans hc)
  exact ⟨Complex.ofReal_injective (hx.trans he.symm),α,β,ha,hm,hx.symm⟩

theorem harmonic_kirillov_integral (v : (L).D.X π)
    (hv : v ∈ invariantSpace (L).D (A.family.levels 0) π) (r : ℕ) :
    (∫ y in sphericalSet w r, (L).D.ρ π (pglAtHomeo w y) v ∂sphericalHaar w) =
      ((↑(q^((r:ℝ)/2)) : ℂ) * (Typical.U r (harmonicEigen w L A π):ℂ)) • v := by
  have e := harmonic_kl_action w L A (harmonic_kirillov_mass w T A)
    (mixed_trace_exact w) r π v hv
  have h : (∫ g, pglShell w r g • (L).D.ρ π g v ∂localPGLHaar w) =
      (Typical.U r (harmonicEigen w L A π):ℂ) • v := by
    refine Eq.trans (integral_congr_ae ?_) e
    exact Eventually.of_forall fun g => congrArg (fun z : ℂ => z • (L).D.ρ π g v)
      (harmonic_kirillov_shell w T r g).symm
  rw [harmonic_shell_pullback w r _ ((L).D.cont π v)] at h
  apply smul_right_injective _ (Complex.ofReal_ne_zero.mpr (shell_positive w r).ne')
  refine h.trans ?_
  dsimp only
  rw [smul_smul,← mul_assoc,← Complex.ofReal_mul,shell_cancel,Complex.ofReal_one,one_mul]

variable {x : ℝ} (B : GoodVector w x 0)

theorem harmonic_kirillov_powers
    (hs : (A.label π).1 = 0)
    (hb : (A.family.table π).table.b = (x:ℂ) * (Real.sqrt q:ℂ)⁻¹)
    (U : B.X →ₗᵢ[ℂ] (L).D.X π)
    (eqv : ∀ g z, U (B.ρ g z) = (L).D.ρ π g (U z)) :
    B.AllPowers := by
  have hv : U B.v ∈ invariantSpace (L).D (A.family.levels 0) π := by
    intro g hg
    have h : g ∈ (A.family.levels 0 : Set (L).D.G) := hg
    rw [harmonic_kirillov_level] at h
    rw [← eqv,B.fixed g h]
  obtain ⟨hx,α,β,_,hm,he⟩ := harmonic_kirillov_satake w T A π hs hb
  refine ⟨α,β,hm,he,fun r _ => ?_⟩
  apply U.injective
  rw [← U.integral_comp_comm (μ := (sphericalHaar w).restrict (sphericalSet w r))
    (fun y => B.ρ (pglAtHomeo w y) B.v),map_smul,satake_polynomial α β hm x he]
  simp_rw [eqv]
  rw [congrArg (Typical.U r) hx]
  exact harmonic_kirillov_integral w T A π _ hv r


end Local
attribute [local instance] realPGLMeas

variable {F ι H : Type} [Field F] [NumberField F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : Set (Ideal (𝓞 F))} {K : ℝ}
    {E : Finset (FinitePlace F)} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {x : ι → Places S K → ℝ} {ν : InfinitePlace F → Measure RealPGL}
    {n : InfinitePlace F → ℕ}

theorem harmonic_packet_kirillov_powers (P : PacketModel E τ L component l (fun _ => 0) x ν n H)
    (matchAt : ∀ (i : l) (j : Places S K), let w := goodPlace j
      ∃ T : HarmonicKirillovData w, let D := harmonicKirillovPlace w T
      ∃ (A : MixedFamily w D) (π : D.D.Ω) (U : (P.good i j).X →ₗᵢ[ℂ] D.D.X π),
        (A.label π).1 = 0 ∧ (A.family.table π).table.b =
          (x i.val j:ℂ) * (Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal):ℂ)⁻¹ ∧
        ∀ g z, U ((P.good i j).ρ g z) = D.D.ρ π g (U z)) :
    P.AllPowers := by
  intro i j
  obtain ⟨T,A,π,U,hs,hb,eqv⟩ := matchAt i j
  exact harmonic_kirillov_powers (goodPlace j) T A π (P.good i j) hs hb U eqv

end QuadraticTwists.Hilbert.Hecke

