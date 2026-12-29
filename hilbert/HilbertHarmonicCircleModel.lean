import HilbertHarmonicTemperedEigen

/-! §23, lines 5221–5225 and 5336–5337. Relate the local dual in inversion
to the unramified circle. The input concerns embeddings of smooth normalized
inductions into the given dual, without a conductor or table comparison.
The two degree-one computations use the same spherical measure. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar projMeas projBorel
  localPGLMeas localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff
  localPGLHaar_isHaar sphericalHaar_finite
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
local notation "G" => LocalPGL (fieldAt w)
variable (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w)) (D : MixedFamily w L) (σ : L.D.Ω)
local notation "V" => invariantSpace L.D (D.family.levels 0) σ

theorem harmonic_circle_table (α : ℂˣ) (ha : ‖(α:ℂ)‖ = 1)
    (hs : (D.label σ).1 = 0)
    (he : ((q:ℂ)+1)*(D.x σ:ℂ) = (Real.sqrt q:ℂ) * ((2*(α:ℂ).re:ℝ):ℂ)) :
    (D.family.table σ).table.b = ((α:ℂ)+(α:ℂ)⁻¹) * (Real.sqrt q:ℂ)⁻¹ := by
  obtain ⟨a,b,hn,hm,hb⟩ := D.unram σ hs
  let β := Units.mk0 a (left_ne_zero_of_mul_eq_one hm)
  have hh : (β:ℂ)⁻¹ = b := inv_eq_of_mul_eq_one_right hm
  rw [← hh] at hb
  have h := (tt_mixed_match w L D σ hs β hn hb).symm.trans he
  have hq : 0 < q := by exact_mod_cast zero_lt_one.trans (one_lt_absNorm w.maximalIdeal)
  have eq := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne') h
  rw [ww_unitary_trace α ha,← eq,← ww_unitary_trace β hn]
  exact hb

theorem harmonic_circle_image (α : ℂˣ) (ha : ‖(α:ℂ)‖ = 1)
    (T : ttPrincipalSpace w α →ₗ[ℂ] L.D.X σ)
    (hn : T (ttPrincipalVector w α) ≠ 0)
    (inter : ∀ (g : G) f, T (ttPrincipalAction w α g f) = L.D.ρ σ (originalEquiv w L g) (T f)) :
    (D.label σ).1 = 0 ∧
    (D.family.table σ).table.b = ((α:ℂ)+(α:ℂ)⁻¹) * (Real.sqrt q:ℂ)⁻¹ := by
  let u := ttPrincipalVector w α
  have fixed (k : G) (hk : k ∈ unitAt w) : T (ttPrincipalAction w α k u) = T u := by
    apply congrArg T
    exact Subtype.ext (funext fun g => tt_principal_right w α g k hk)
  have hu : T u ∈ V := by
    intro g hg
    let k := (originalEquiv w L).symm g
    have hk : k ∈ unitAt w := by
      unfold k
      rw [← original_level w L D.family,Set.mem_preimage,ContinuousMulEquiv.apply_symm_apply]
      exact hg
    have e := fixed k hk
    rw [inter,show originalEquiv w L k = g from (originalEquiv w L).apply_symm_apply g] at e
    exact e
  letI := D.family.finite 0 σ
  have pos : 0 < Module.finrank ℂ (V) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨T u,hu⟩,fun h => hn (congrArg Subtype.val h)⟩
  rw [D.family.dim] at pos
  have hs : (D.label σ).1 = 0 := by omega
  refine ⟨hs,harmonic_circle_table w L D σ α ha hs ?_⟩
  have eig := tt_principal_transfer w α ha T u fixed (by
    intro g z hz
    rw [inter,hz,map_zero])
  have e (y : ProjectiveAt w) : originalEquiv w L (pglAtHomeo w y) = L.H.e y := by
    change L.H.e ((pglAtHomeo w).symm (pglAtHomeo w y)) = _
    rw [Homeomorph.symm_apply_apply]
  simp only [inter,e] at eig
  exact smul_left_injective ℂ hn ((tt_mixed_local w L D σ (mixed_trace_exact w) (T u) hu).symm.trans eig)

theorem harmonic_circle_model
    (occ : ∀ α : ℂˣ, ‖(α:ℂ)‖ = 1 → ∃ (j : L.D.Ω) (T : ttPrincipalSpace w α →ₗ[ℂ] L.D.X j),
      Function.Injective T ∧ ∀ (g : G) f,
        T (ttPrincipalAction w α g f) = L.D.ρ j (originalEquiv w L g) (T f)) :
    harmonicCircleCoverage w L D := by
  intro α ha
  obtain ⟨j,T,inj,inter⟩ := occ α ha
  refine ⟨j,harmonic_circle_image w L D j α ha T ?_ inter⟩
  intro hz
  have h := inj (hz.trans (map_zero T).symm)
  have eq : ttPrincipal w α 1 = 0 := congrFun (congrArg Subtype.val h) 1
  have hq : 0 < q := by exact_mod_cast zero_lt_one.trans (one_lt_absNorm w.maximalIdeal)
  exact zpow_ne_zero _ (div_ne_zero α.ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne')) eq

end QuadraticTwists.Hilbert.Hecke
