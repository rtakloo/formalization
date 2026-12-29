import HilbertMixedBoxCalibration
import HilbertMixedExceptionalSplit

/-! §25, v1 lines 5673–5766. Projected finite and real test factors after calibration. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset
open scoped Classical ENNReal
variable {F : Type} [Field F] [NumberField F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "dF" => localExponent (differentIdeal ℤ (𝓞 F))
attribute [local instance] adelicMeas adelicBorel localMeas localBorel localProper hHaar
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

theorem mixed_stage_local_product (T E : Finset P)
    (ν : ∀ w : P, Measure (fieldAt w)) [∀ w, SigmaFinite (ν w)]
    (f : ∀ w : P, fieldAt w × fieldAt w → ℂ)
    (hb : ∀ w ∈ E, Integrable (f w) (mixedSplitExceptional dF ν w))
    (hu : ∀ w ∈ T \ E, Integrable (f w) (mixedSplitPair ν w)) :
    Integrable (fun p : ∀ w : T, fieldAt w.val × fieldAt w.val =>
      ∏ w : T, f w.val (p w)) (Measure.pi fun w : T => mixedSplitPair ν w.val) := by
  letI : ∀ w : T, MeasureSpace (fieldAt w.val × fieldAt w.val) :=
    fun w => ⟨mixedSplitPair ν w.val⟩
  letI : ∀ w : T, SigmaFinite (volume : Measure (fieldAt w.val × fieldAt w.val)) :=
    fun w => by
      change SigmaFinite (mixedSplitPair ν w.val)
      unfold mixedSplitPair
      infer_instance
  apply Integrable.fintype_prod_dep (f := fun w : T => f w.val)
  intro w
  by_cases he : w.val ∈ E
  · have hi := hb w.val he
    rw [mixed_split_additive,integrable_smul_measure (different_range dF w.val).1
      ((different_range dF w.val).2.trans_lt ENNReal.one_lt_top).ne] at hi
    exact hi
  exact hu w.val (mem_sdiff.mpr ⟨w.property,he⟩)

variable [IsTotallyReal F]

theorem mixed_stage_factors (T E : Finset P) (h : E ⊆ T) (hE : ∀ w ∉ E, dF w = 0)
    (μ : Measure A)
    (hm : μ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
    (ν : ∀ w : P, Measure (fieldAt w)ˣ) [∀ w, SigmaFinite (ν w)]
    (ρ : Measure ℝˣ) [ρ.IsHaarMeasure]
    (hρ : ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (f : ∀ w : P, fieldAt w × fieldAt w → ℂ) (g : V → ℝ × ℝ → ℂ)
    (hb : ∀ w ∈ E, Integrable (f w) (mixedSplitExceptional dF (fun v => (ν v).map Units.val) w))
    (hu : ∀ w ∈ T \ E, Integrable (f w) (mixedSplitPair (fun v => (ν v).map Units.val) w))
    (hg : ∀ j, Integrable (g j)
      ((volume.withDensity (fun z : ℝ => ENNReal.ofReal (|z|⁻¹))).prod volume)) :
    let m := ((Measure.pi fun w : T => ν w.val).prod (Measure.pi fun _ : V => ρ)).prod
      (μ (stdBox F) • lineHaar T)
    let nuField := fun w : P => (ν w).map Units.val
    let B := Measure.pi fun w : E => mixedSplitExceptional dF nuField w.val
    let U := Measure.pi fun w : ↥(T \ E) => mixedSplitPair nuField w.val
    let R := (volume.withDensity (fun z : ℝ => ENNReal.ofReal (|z|⁻¹))).prod (volume : Measure ℝ)
    let G := fun (S : Finset P) (p : ∀ w : S, fieldAt w.val × fieldAt w.val) =>
      ∏ w : S, f w.val (p w)
    let H := fun p : ((∀ w : T, (fieldAt w.val)ˣ) × (V → ℝˣ)) × ((∀ w : T, fieldAt w.val) × (V → ℝ)) =>
      G T (mixedFinitePair (fun w : T => fieldAt w.val) (p.1.1,p.2.1)) * ∏ j, g j ((p.1.2 j).val,p.2.2 j)
    Integrable H m ∧
    (∫ p, H p ∂m) = (∫ x, G E x ∂B) * (∫ x, G (T \ E) x ∂U) * ∏ j, ∫ y, g j y ∂R ∧
    (∫ p, ‖H p‖ ∂m) = (∫ x, ‖G E x‖ ∂B) * (∫ x, ‖G (T \ E) x‖ ∂U) * ∏ j, ∫ y, ‖g j y‖ ∂R := by
  intro m nuField B U R G H
  haveI : ∀ w, SigmaFinite (nuField w) := fun w =>
    (mixed_finite_val_emb (fun v : P => fieldAt v) w).sigmaFinite_map
  have hf := mixed_stage_local_product T E nuField f hb hu
  obtain ⟨hi,hv,hn⟩ := mixed_calibrated_axes T E hE μ hm ν ρ hρ (G T) g hf hg
  obtain ⟨sv,sn⟩ := mixed_exceptional_split dF nuField E T h f
  rw [integral_smul_measure] at sv sn
  refine ⟨hi,hv.trans ?_,hn.trans ?_⟩
  · rw [← smul_mul_assoc]
    exact congrArg (· * (∏ j, ∫ y, g j y ∂R)) sv
  rw [← smul_mul_assoc]
  exact congrArg (· * (∏ j, ∫ y, ‖g j y‖ ∂R)) sn

end QuadraticTwists.Hilbert.Hecke
