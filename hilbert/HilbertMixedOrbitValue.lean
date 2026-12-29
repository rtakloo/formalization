import HilbertMixedStageNorm
import HilbertMixedStageValue

/-! §25, v1 lines 5673–5766. Integrability and signed evaluation orbit by orbit.
The enlargement of the two finite thresholds depends on the orbit. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical ENNReal
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "A" => AdeleRing (𝓞 F) F
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] localMeas localBorel localProper mixedUnitBorel mixedUnitCountable
  mixedIdeleMeas mixedIdeleBorel
variable (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) (ρ : Measure ℝˣ)
variable [∀ w, (ν w).IsHaarMeasure] [ρ.IsHaarMeasure]
variable (μ : Measure (AdeleRing (𝓞 F) F)ˣ) [μ.IsHaarMeasure] [Countable F]
variable (h : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (hm : μ (mixedIdeleStd F) = (∏ _v : InfinitePlace F, ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)))
attribute [local instance] adelicMeas adelicBorel
variable (η : Measure (AdeleRing (𝓞 F) F)) [η.IsAddHaarMeasure]
open Oscillation
variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
  (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))

variable {S : Set (Ideal (𝓞 F))} {K : ℝ} (r : Places S K → ℕ)
variable (n : InfinitePlace F → ℕ)
variable (hρ : ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
  (hη : η (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
  (hE : ∀ w ∉ E, localExponent (differentIdeal ℤ (𝓞 F)) w = 0)
  (hc : ∀ w ∉ E, BallConductor (F:=F) w (τ w) 0)
  (hb : ∀ w ∈ E, BallConductor (F:=F) w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (hn : ∀ j, 3 ≤ n j) (he : ∀ j, Even (n j+1))

include h hρ hη hE hc hb hn he
omit [η.IsAddHaarMeasure] [Countable F] in
theorem mixed_stage_value (δ : Option F) :
    ∃ U : Finset P, E ⊆ U ∧ ∀ T : Finset P, U ⊆ T →
      let M := ((Measure.pi fun w : T => ν w.val).prod (Measure.pi fun _ : V => ρ)).prod
        (η (stdBox F) • lineHaar T)
      Integrable (mixedStageTest T E τ L r n δ) M ∧
      (∫ p, mixedStageTest T E τ L r n δ p ∂M) =
        mixedCellValue E τ L (fun w => (ν w).map Units.val) n r δ := by
  haveI : ∀ w, SigmaFinite (ν w) := fun w => mixed_finite_unit_sigma w (ν w)
  let v := fun w : P => (ν w).map Units.val
  haveI : ∀ w, SigmaFinite (v w) := fun w => mixed_unit_map_sigma (ν w)
  have inv (w : P) (_ : w ∉ E) := mixed_field_dilation ν w
  have mass (w : P) (_ : w ∉ E) : v w (unitShell w) = 1 := by
    unfold v
    rw [Measure.map_apply (mixed_unit_embedding (fieldAt w)).measurable (shell_meas w)]
    exact h w
  obtain ⟨U,hd,hU⟩ := mixed_good_stages E τ L v r inv mass hc δ
  refine ⟨E ∪ U,subset_union_left,?_⟩
  intro T hT M
  have hsub : U ⊆ T \ E := fun w hw =>
    mem_sdiff.mpr ⟨hT (mem_union_right _ hw),disjoint_left.mp hd hw⟩
  have hg := hU (T \ E) hsub sdiff_disjoint
  let f := fun w : P => mixedTestAt E τ L r w (δ.map (FinitePlace.embedding w.maximalIdeal))
  let d := fun j : V => δ.map (fun x => arch IsTotallyReal.isReal x j)
  have heq (w : E) := mixed_stage_exceptional E τ L ν h w.val w.property
  have hbad : ∀ w ∈ E, Integrable (f w)
      (mixedSplitExceptional (localExponent (differentIdeal ℤ (𝓞 F))) v w) := by
    intro w hw
    rw [mixed_stage_exceptional E τ L ν h w hw,mixedPunctured]
    apply Integrable.restrict
    let N := L w hw
    have eq : f w = fun p => τ w p.2 * mixedOriginal w N
        (mixedMatrix p.1 (δ.map (FinitePlace.embedding w.maximalIdeal)) p.2 * rowScale N.Δ 1) :=
      funext (mixed_test_at_bad E τ L r w hw _)
    rw [eq]
    cases δ with
    | none => exact (mixed_identity_joint w N (hb w hw)).1
    | some t =>
      obtain ⟨_,_,_,ht⟩ := mixed_local_bound w N (hb w hw)
      exact (ht (FinitePlace.embedding w.maximalIdeal t)).1
  have hgood : ∀ w ∈ T \ E, Integrable (f w) (mixedSplitPair v w) :=
    fun w hw => (mixed_good_stage_factor E τ L v r inv mass hc δ w (mem_sdiff.mp hw).2).1
  have hr := fun j => mixed_real_density (n j) (hn j) (he j) (d j)
  obtain ⟨hint,hv,_⟩ := mixed_stage_factors T E (subset_union_left.trans hT) hE η hη ν ρ hρ
    f (fun j => mixedRealRaw (n j) (d j)) hbad hgood (fun j => (hr j).1)
  have hba := (mixed_bad_integral E τ L r hb δ).2
  rw [← funext heq] at hba
  exact ⟨hint,hv.trans (congrArg₂ (· * ·) (congrArg₂ (· * ·) hba hg.2)
    (Finset.prod_congr rfl fun j _ => (hr j).2))⟩

include hm in
theorem mixed_adele_value (δ : Option F) :
    Integrable (mixedAdeleTest E τ L r n δ) (μ.prod η) ∧
    (∫ p, mixedAdeleTest E τ L r n δ p ∂μ.prod η) =
      mixedCellValue E τ L (fun w => (ν w).map Units.val) n r δ := by
  obtain ⟨U,_,hu⟩ := mixed_adele_integral ν ρ μ h hm η E τ L r n δ hc hb he
  obtain ⟨W,_,hw⟩ := mixed_stage_value ν ρ h η E τ L r n hρ hη hE hc hb hn he δ
  obtain ⟨hi,hv⟩ := hu (U ∪ W) subset_union_left
  obtain ⟨hj,ha⟩ := hw (U ∪ W) subset_union_right
  exact ⟨hi.mpr hj,hv.trans ha⟩

end QuadraticTwists.Hilbert.Hecke
