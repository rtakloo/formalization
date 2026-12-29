import HilbertMixedCalibratedEstimate
import HilbertDifferentDiscriminant

/-! §25, v1 lines 5669–5766. Enlarge the prescribed finite set by the
support of the different. Keep the original tests at old places and
the extra local factors at newly included places. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical ENNReal
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "A" => AdeleRing (𝓞 F) F
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] localMeas localBorel localProper mixedUnitBorel mixedUnitCountable
  mixedIdeleMeas mixedIdeleBorel
attribute [local instance] adelicMeas adelicBorel axisAction addA mixedTorusAction
  mixedTorusVAdd mixedPlaneAction
open Oscillation
open IsDedekindDomain
local notation "𝔇" => differentIdeal ℤ (𝓞 F)

def mixedBadSet (S : Finset P) : Finset P :=
  S ∪ ((Ideal.finite_factors (trace_different_nonzero F)).toFinset.map
    (FinitePlace.equivHeightOneSpectrum (K := F)).symm.toEmbedding)

theorem mixed_bad_mem (S : Finset P) (w : P) :
    w ∈ mixedBadSet S ↔ w ∈ S ∨ w.maximalIdeal.asIdeal ∣ 𝔇 := by
  let e : P ≃ HeightOneSpectrum (𝓞 F) := FinitePlace.equivHeightOneSpectrum
  rw [mixedBadSet, mem_union, mem_map]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨v,hv,rfl⟩
    change (e (e.symm v)).asIdeal ∣ 𝔇
    rw [e.apply_symm_apply]
    exact (Ideal.finite_factors (trace_different_nonzero F)).mem_toFinset.mp hv
  intro h
  exact ⟨e w,(Ideal.finite_factors (trace_different_nonzero F)).mem_toFinset.mpr h,
    e.symm_apply_apply w⟩

theorem mixed_bad_admissible (S : Finset P) (I : Ideal (𝓞 F)) (hI : I ≠ 0) :
    (∀ w ∈ mixedBadSet S, ¬ w.maximalIdeal.asIdeal ∣ I) ↔
      (∀ w ∈ S, localExponent I w = 0) ∧
      (∀ w : P, localExponent 𝔇 w ≠ 0 → localExponent I w = 0) := by
  have aux (w : P) : (¬ w.maximalIdeal.asIdeal ∣ I) ↔ localExponent I w = 0 :=
    (not_congr (Associates.count_ne_zero_iff_dvd hI w.maximalIdeal.irreducible).symm).trans
      not_not
  have hd (w : P) : localExponent 𝔇 w ≠ 0 ↔ w.maximalIdeal.asIdeal ∣ 𝔇 :=
    Associates.count_ne_zero_iff_dvd (trace_different_nonzero F) w.maximalIdeal.irreducible
  simp_rw [mixed_bad_mem, aux, hd]
  exact ⟨fun h => ⟨fun w hw => h w (.inl hw), fun w hw => h w (.inr hw)⟩,
    fun h w hw => hw.elim (h.1 w) (h.2 w)⟩

theorem mixed_bad_split (S : Finset P)
    (L : ∀ w ∈ mixedBadSet S, TracePlace w (mixedTraceChar w) (localExponent 𝔇 w)) :
    let E := mixedBadSet S
    let old := fun w (hw : w ∈ S) => L w ((mixed_bad_mem S w).mpr (.inl hw))
    let extra := fun w (hw : w ∈ E \ S) => L w (mem_sdiff.mp hw).1
    (∀ w ∈ S, (originalTests E mixedTraceChar L).test w =
      (originalTests S mixedTraceChar old).test w) ∧
    ∀ b : Bool, mixedBProduct E mixedTraceChar L b =
      mixedBProduct S mixedTraceChar old b * mixedBProduct (E \ S) mixedTraceChar extra b := by
  intro E old extra
  have h : S ⊆ E := fun w hw => (mixed_bad_mem S w).mpr (.inl hw)
  constructor
  · intro w hw
    simp only [originalTests,dif_pos hw,dif_pos (h hw)]
    rfl
  intro b
  let f := fun w : P => if hw : w ∈ E then
    ∫ y, mixedOriginal w (L w hw) (mixedMatrix y⁻¹ (if b then some 0 else none) 0) ∂(L w hw).P.ν
    else 1
  have eq (T : Finset P) (ht : T ⊆ E) :
      mixedBProduct T mixedTraceChar (fun w hw => L w (ht hw)) b = ∏ w ∈ T, f w := by
    rw [← prod_attach T]
    apply prod_congr rfl
    intro w _
    unfold f
    rw [dif_pos (ht w.property)]
  exact (eq E (Subset.refl _)).trans ((prod_sdiff h (f:=f)).symm.trans
    ((mul_comm _ _).trans (congrArg₂ (· * ·) (eq S h).symm (eq (E \ S) sdiff_subset).symm)))

variable (F) [IsTotallyReal F] [Countable F]

theorem mixed_bad_set_estimate :
    ∃ (ν : ∀ w : P, Measure (fieldAt w)ˣ) (ρ : Measure ℝˣ) (μ : Measure Aˣ) (η : Measure A),
      (∀ w, (ν w).IsHaarMeasure) ∧ ρ.IsHaarMeasure ∧ μ.IsHaarMeasure ∧ η.IsAddHaarMeasure ∧
      (∀ w, ν w (Units.val ⁻¹' unitShell w) = 1) ∧
      ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2) ∧
      μ (mixedIdeleStd F) = (∏ _v : V, ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)) ∧
      η (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹ ∧
      ∃ (s : Set Aˣ) (t : Set A), MeasurableSet s ∧ MeasurableSet t ∧
      IsAddFundamentalDomain (Additive Fˣ) s μ ∧ IsAddFundamentalDomain F t η ∧
      ∀ (S : Finset P) (L : ∀ w ∈ mixedBadSet S, TracePlace w (mixedTraceChar w)
        (localExponent 𝔇 w)), (∀ w hw, MixedFamily w (L w hw)) → FourierOne →
      let E := mixedBadSet S
      let old := fun w (hw : w ∈ S) => L w ((mixed_bad_mem S w).mpr (.inl hw))
      let extra := fun w (hw : w ∈ E \ S) => L w (mem_sdiff.mp hw).1
      let B := fun b => mixedBProduct S mixedTraceChar old b *
        mixedBProduct (E \ S) mixedTraceChar extra b
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : V → ℕ, (∀ j, 3 ≤ n j) → (∀ j, Even (n j+1)) →
      ∀ K : ℝ, (∏ j, mixedWeights n j) = K →
      ∀ I : Ideal (𝓞 F), I ≠ 0 → (Ideal.absNorm I:ℝ) ≤ K →
      (∀ w ∈ S, localExponent I w = 0) →
      (∀ w : P, localExponent 𝔇 w ≠ 0 → localExponent I w = 0) →
      ‖mixedTraceIntegral μ η E L s t n K I / (mixedDen E n:ℂ) -
        mixedBPlus n (B false) (B true) * (↑((Ideal.absNorm I:ℝ)^(-(1:ℝ)/2)) : ℂ)‖ ≤
        C * K^(-3/2+ε) * (Ideal.absNorm I:ℝ)^(5/2+ε) := by
  obtain ⟨ν,ρ,μ,η,hν,hρ,hμ,hη,h,hr,hm,ha,s,t,ms,mt,hs,ht,hbound⟩ :=
    mixed_calibrated_estimate F
  refine ⟨ν,ρ,μ,η,hν,hρ,hμ,hη,h,hr,hm,ha,s,t,ms,mt,hs,ht,?_⟩
  intro S L D hf E old extra B ε hε
  have cover (w : P) (hw : w.maximalIdeal.asIdeal ∣ 𝔇) : w ∈ E :=
    (mixed_bad_mem S w).mpr (.inr hw)
  obtain ⟨C,hC,heps⟩ := hbound E L cover (different_norm_discriminant F) D hf ε hε
  refine ⟨C,hC,?_⟩
  intro n hn he K hK I hi hu hS hD
  have hl : 1 ≤ (Ideal.absNorm I : ℝ) := by
    have hn : Ideal.absNorm I ≠ 0 := fun h0 => hi (Ideal.absNorm_eq_zero_iff.mp h0)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have cop := (mixed_bad_admissible S I hi).mpr ⟨hS,hD⟩
  have htst := (heps n hn he K hK I hl hu cop s t hs ht).2
  have eq (b : Bool) : mixedBProduct E mixedTraceChar L b = B b :=
    (mixed_bad_split S L).2 b
  rw [eq false,eq true] at htst
  exact htst

end QuadraticTwists.Hilbert.Hecke
