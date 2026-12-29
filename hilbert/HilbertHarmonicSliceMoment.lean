import HilbertHarmonicTemperedEigen
import HilbertHarmonicTwistEuler

/-! §24, lines 5503–5519. Project a spherical vector to a nonzero
local fixed vector before transporting the newvector back into the
indexed summand. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical InnerProductSpace ComplexConjugate
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar finitePGLHaar_isHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
    (w : FinitePlace F) (ν : InfinitePlace F → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
    (n : InfinitePlace F → ℕ) (N : Ideal (𝓞 F))
local notation "m" => finitePGLHaar F
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)
local notation "R" => traceRight (finitePGLHaar F) ν
local notation "V" => KLFixed ν (harmonicArchSpace ν n) N
local notation "M" => harmonicUnitSpace w ν
local notation "G" => LocalPGL (fieldAt w)
local notation "J" => (fun g => ((ttFiniteInsert w g,1) : TraceGroup F))
local notation "U" => unitAt w

open ContinuousLinearMap
variable (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (D : MixedFamily w L) (σ : L.D.Ω) (Q : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)))
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)

theorem harmonic_slice_unramified
    (red : harmonicReducing ν Q)
    (irr : ∀ Y, Y ≤ Q → Y ≠ ⊥ → harmonicReducing ν Y → Y = Q)
    (slice : harmonicHasSlice w L m ν Q σ)
    (sph : ∃ y ∈ Q, y ∈ M ∧ y ≠ 0) : (D.label σ).1 = 0 := by
  obtain ⟨A,hin,hA⟩ := slice
  obtain ⟨y,hy,fy,ny⟩ := sph
  have hn : A (L.h σ) ≠ 0 := by
    intro h
    have e := A.injective (h.trans (map_zero A).symm)
    have he := L.H.unit σ
    simp [e] at he
  obtain ⟨B,act,tot⟩ := harmonic_slice_total w m ν L σ A.toContinuousLinearMap hA
    Q red.1 red.2 (fun Y sub ne cl inv => irr Y sub ne ⟨cl,inv⟩) _ (hin _) hn
  obtain ⟨b,hb,ne⟩ := harmonic_find_slice B y ny (tot hy)
  let W := invariantSpace L.D (D.family.levels 0) σ
  have fix : adjoint b y ∈ W := by
    intro k hk
    obtain ⟨r,hr,rfl⟩ := (D.family.member 0 k).mp hk
    have h : pglAtHomeo w (projAt w r) ∈ unitAt w := by
      rw [← level_zero_unit,Set.mem_preimage,Homeomorph.symm_apply_apply]
      exact ⟨r,hr,rfl⟩
    exact (tt_mixed_adjoint w L ν σ b (act b hb) (projAt w r) y).symm.trans
      (congrArg (adjoint b) (fy _ h))
  letI := D.family.finite 0 σ
  have pos : 0 < Module.finrank ℂ W := Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨_,fix⟩,fun e => ne (congrArg Subtype.val e)⟩
  have dim : Module.finrank ℂ W = 1-(D.label σ).1 := D.family.dim 0 σ
  omega

theorem harmonic_slice_new_eigen
    (slice : harmonicHasSlice w L m ν Q σ) (hs : (D.label σ).1 = 0) :
    ∃ z ∈ Q, z ∈ M ∧ z ≠ 0 ∧
      harmonicDegreeOne w ν z = (((q:ℂ)+1)*(D.x σ:ℂ)) • z := by
  obtain ⟨A,hin,hA⟩ := slice
  let u := oldVector (D.family.table σ).table 0
  obtain ⟨ne,fix,_⟩ := harmonic_new_line w L D σ 0 hs
  have action (y : ProjectiveAt w) :
      A (L.D.ρ σ (L.H.e y) u) = R (J (pglAtHomeo w y)) (A u) := by
    obtain ⟨r,hr⟩ := pglAt_surj w (pglAtHomeo w y)
    have eq : projAt w r = y := (pglAtHomeo w).injective hr
    rw [← eq]
    exact hA r u
  refine ⟨A u,hin _,?_,fun h => ne (A.injective (h.trans (map_zero A).symm)),?_⟩
  · intro k hk
    rw [← level_zero_unit,Set.mem_preimage] at hk
    obtain ⟨r,hr,he⟩ := hk
    rw [← (pglAtHomeo w).apply_symm_apply k,← action,← he]
    exact congrArg A (fix _ ((D.family.member 0 _).mpr ⟨r,hr,rfl⟩))
  unfold harmonicDegreeOne
  simp_rw [← action]
  rw [A.integral_comp_comm (fun y => L.D.ρ σ (L.H.e y) u),
    tt_mixed_local w L D σ (mixed_trace_exact w) u fix,map_smul]

theorem harmonic_slice_moment
    (red : harmonicReducing ν Q)
    (irr : ∀ Y, Y ≤ Q → Y ≠ ⊥ → harmonicReducing ν Y → Y = Q)
    (slice : harmonicHasSlice w L m ν Q σ)
    (α : ℂˣ) (ha : (D.label σ).1 = 0 → ‖(α:ℂ)‖ = 1)
    (a d : ℂ) (roots : a + d = (Real.sqrt q:ℂ) * oldFirst (D.family.table σ).table)
    (ray : (D.label σ).1 = 0 → a + d = (α:ℂ)+(α:ℂ)⁻¹)
    (sph : ∃ y ∈ Q, y ∈ M ∧ y ≠ 0) :
    ∃ z ∈ Q, z ∈ M ∧ z ≠ 0 ∧
      ⟪z,harmonicDegreeOne w ν z⟫_ℂ =
        ((Real.sqrt q:ℂ) * ((2*(α:ℂ).re:ℝ):ℂ)) * ⟪z,z⟫_ℂ := by
  have hs := harmonic_slice_unramified w ν L D σ Q red irr slice sph
  obtain ⟨z,hz,fz,nz,eig⟩ := harmonic_slice_new_eigen w ν L D σ Q slice hs
  have hq : 0 < q := by exact_mod_cast zero_lt_one.trans (one_lt_absNorm w.maximalIdeal)
  have hn := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'
  have hb : (D.family.table σ).table.b = ((α:ℂ)+(α:ℂ)⁻¹) * (Real.sqrt q:ℂ)⁻¹ := by
    rw [← ray hs,roots,oldFirst,if_pos (show (D.label σ).1 ≤ 1 by omega)]
    field_simp
  refine ⟨z,hz,fz,nz,?_⟩
  rw [eig,inner_smul_right,tt_mixed_match w L D σ hs α (ha hs) hb]

end QuadraticTwists.Hilbert.Hecke
