import HilbertHarmonicFixedConductor
import HilbertMixedSampleExterior
import HilbertLocalShift
import HilbertOldspace

/-! §22, line 5090. A level-one vector of a summand with spherical local
component is detected by the unit invariants and one diagonal translate.
The two-dimensional calculation takes place on the local slice. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace
attribute [local instance] localMeas localBorel localProper hHaar
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 300000
variable {F : Type} [Field F] [NumberField F]

section Local
variable (w : FinitePlace F) {τ : fieldAt w → ℂ} {d : ℕ}
    (L : TracePlace w τ d) (D : MixedFamily w L) (σ : L.D.Ω)
local notation "K₀" => ambientKirillov w L.D L.ψ L.P L.h L.H
local notation "R₀" => ambientRealization w L.D L.ψ L.P L.h L.H

/-- At conductor zero the two oldvectors detect the whole level-one fixed space. -/
theorem harmonic_old_local_detection (hc : (D.label σ).1 = 0)
    (t : L.D.X σ) (ht : t ∈ invariantSpace L.D (D.family.levels 1) σ)
    (h₀ : ⟪oldVector (D.family.table σ).table 0,t⟫_ℂ = 0)
    (h₁ : ⟪oldVector (D.family.table σ).table 1,t⟫_ℂ = 0) : t = 0 := by
  let B := D.family.table σ
  have span : oldSpace B.table 1 = invariantSpace L.D (D.family.levels 1) σ := by
    refine @old_span (L.D.X σ) _ _ _ _ B.table 1 (invariantSpace L.D (D.family.levels 1) σ)
      (D.family.finite 1 σ) (D.family.dim 1 σ) ?_
    intro j hj g hg
    obtain ⟨r,hr,rfl⟩ := (D.family.member 1 g).mp hg
    obtain ⟨z,hz,hn,he⟩ := B.translate j
    rw [he]
    exact oldvector_level w K₀ R₀ σ hj z hz hn _ B.fixed r hr
  have ker : oldSpace B.table 1 ≤ LinearMap.ker (innerSL ℂ t).toLinearMap := by
    unfold oldSpace
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change ⟪t,oldVector B.table j.val⟫_ℂ = 0
    have hj : j.val < 1 + 1 - (D.label σ).1 := j.isLt
    rcases (show j.val = 0 ∨ j.val = 1 by omega) with e|e
    · rw [e]
      exact inner_eq_zero_symm.mp h₀
    rw [e]
    exact inner_eq_zero_symm.mp h₁
  rw [span] at ker
  exact (inner_self_eq_zero (𝕜:=ℂ)).mp (show ⟪t,t⟫_ℂ = 0 from ker ht)

end Local

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  finitePGLHaar_isHaar projMeas projBorel localPGLMeas localPGLBorel placePGLCompact
  placePGLCountable localPGLHausdorff localPGLHaar_isHaar

variable [IsTotallyReal F] [Countable F]
    (w : FinitePlace F) (ν : InfinitePlace F → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
    (N : Ideal (𝓞 F))
    (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (D : MixedFamily w L) (σ : L.D.Ω)
local notation "m" => finitePGLHaar F
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)
local notation "R" => traceRight (finitePGLHaar F) ν
local notation "M" => harmonicUnitSpace w ν
local notation "J" => (fun g => ((ttFiniteInsert w g,1) : TraceGroup F))
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)

/-- Totality lets the detecting slice depend on the vector δ. Orthogonality
is tested against the ambient unit invariants, without a multiplicity bound. -/
theorem harmonic_old_detection (Q X : Submodule ℂ H)
    (red : harmonicReducing ν Q)
    (irr : ∀ Y, Y ≤ Q → Y ≠ ⊥ → harmonicReducing ν Y → Y = Q)
    (slice : harmonicHasSlice w L m ν Q σ)
    (lev : localExponent N w = 1) (hc : (D.label σ).1 = 0)
    (a : fieldAt w) (ha : a ≠ 0) (hn : ‖a‖ = q^1)
    (δ : H) (hδ : δ ∈ KLFixed ν X N ⊓ Q)
    (h₀ : ∀ u ∈ M, ⟪u,δ⟫_ℂ = 0)
    (h₁ : ∀ u ∈ M, ⟪R (J (shiftAt w a ha)) u,δ⟫_ℂ = 0) : δ = 0 := by
  obtain ⟨A,hin,hA⟩ := slice
  have nz : A (L.h σ) ≠ 0 := by
    intro h
    have e := A.injective (h.trans (map_zero A).symm)
    have he := L.H.unit σ
    simp [e] at he
  obtain ⟨B,act,tot⟩ := harmonic_slice_total w m ν L σ A.toContinuousLinearMap hA
    Q red.1 red.2 (fun Y sub ne cl inv => irr Y sub ne ⟨cl,inv⟩) _ (hin _) nz
  by_contra ne
  obtain ⟨b,hb,hit⟩ := harmonic_find_slice B δ ne (tot hδ.2)
  have fix : adjoint b δ ∈ invariantSpace L.D (D.family.levels 1) σ := by
    intro k hk
    obtain ⟨r,hr,rfl⟩ := (D.family.member 1 k).mp hk
    have hu : ttFiniteInsert w (pglAtHomeo w (projAt w r)) ∈ KLLevelSet N := by
      intro j
      by_cases e : j = w
      · subst j
        rw [tt_finsert_same,lev,kOneImage_eq]
        exact ⟨r,hr,rfl⟩
      rw [tt_finsert_other _ _ e]
      exact harmonic_kl_one N j
    exact (tt_mixed_adjoint w L ν σ b (act b hb) (projAt w r) δ).symm.trans
      (congrArg (adjoint b) (hδ.1.2 _ hu))
  let T := D.family.table σ
  let v := fun j => oldVector T.table j
  have unit : b (v 0) ∈ M := by
    intro k hk
    rw [← kOneImage_zero,kOneImage_eq] at hk
    obtain ⟨r,hr,rfl⟩ := hk
    have hr' : levelRep w (D.label σ).1 r := by rw [hc]; exact hr
    exact (act b hb r (v 0)).symm.trans (congrArg b (T.fixed r hr'))
  have tr : L.D.ρ σ (L.H.e (projAt w (deltaShiftRep w a ha))) (v 0) = v 1 :=
    mixed_old_translate w L σ T 1 a ha hn
  have shifted : b (v 1) = R (J (shiftAt w a ha)) (b (v 0)) :=
    (congrArg b tr.symm).trans (act b hb (deltaShiftRep w a ha) (v 0))
  apply hit
  apply harmonic_old_local_detection w L D σ hc _ fix
  · exact (adjoint_inner_right b (v 0) δ).trans (h₀ _ unit)
  exact (adjoint_inner_right b (v 1) δ).trans
    ((congrArg (fun z : H => ⟪z,δ⟫_ℂ) shifted).trans (h₁ _ unit))

end QuadraticTwists.Hilbert.Hecke
