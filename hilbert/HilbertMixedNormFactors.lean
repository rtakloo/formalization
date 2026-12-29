import HilbertMixedStageFactors
import HilbertMixedTestMatch
import HilbertMixedFiniteBound

/-! §25, v1 lines 5700–5733. Regular integrals of norms at finite stages.
The stage depends on the orbit. No interchange with an orbit sum is used. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

theorem mixed_pi_norm {ι : Type} [Fintype ι] {X : ι → Type}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [hμ : ∀ i, SigmaFinite (μ i)]
    (f : ∀ i, X i → ℂ) :
    (∫ x : ∀ i, X i, ‖∏ i, f i (x i)‖ ∂Measure.pi μ) = ∏ i, ∫ x, ‖f i x‖ ∂μ i := by
  letI : ∀ i, MeasureSpace (X i) := fun i => { volume := μ i }
  letI : ∀ i, SigmaFinite (volume : Measure (X i)) := hμ
  simp only [norm_prod]
  exact integral_fintype_prod_eq_prod ι (E := X) (fun i x => ‖f i x‖)

variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F

theorem mixed_norm_puncture (w : P) (μ : Measure (fieldAt w × fieldAt w))
    (f : fieldAt w × fieldAt w → ℂ) (hz : ∀ b, f (0,b) = 0) :
    (∫ p, ‖f p‖ ∂μ.restrict (({0}ᶜ : Set (fieldAt w)) ×ˢ Set.univ)) =
      ∫ p, ‖f p‖ ∂μ := by
  have hm : MeasurableSet (({0}ᶜ : Set (fieldAt w)) ×ˢ (Set.univ : Set (fieldAt w))) :=
    (measurableSet_singleton _).compl.prod MeasurableSet.univ
  rw [← integral_indicator hm]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall ?_
  rintro ⟨z,u⟩
  by_cases h0 : z = 0 <;> simp [Set.indicator,h0,hz]

variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
  (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
variable (ν : ∀ w : FinitePlace F, Measure (fieldAt w))
variable {S : Set (Ideal (𝓞 F))} {K : ℝ} (r : Places S K → ℕ)

local notation "dF" => localExponent (differentIdeal ℤ (𝓞 F))

def mixedNormTest (t : Fˣ) (w : P) :=
  mixedTestAt E τ L r w (some (FinitePlace.embedding w.maximalIdeal (t:F)))

variable
  (matchE : ∀ w (hw : w ∈ E), (ν w).restrict {0}ᶜ = (L w hw).P.ν.restrict {0}ᶜ)
  (hexc : ∀ w ∈ E, BallConductor (F:=F) w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (inv : ∀ w ∉ E, ∀ a : fieldAt w, a ≠ 0 → MeasurePreserving (fun z => a*z) (ν w) (ν w))
  (mass : ∀ w ∉ E, ν w (unitShell w) = 1)
  (hc : ∀ w ∉ E, BallConductor (F:=F) w (τ w) 0)

include matchE hexc in
theorem mixed_bad_norm_local (t : Fˣ) (w : P) (hw : w ∈ E) :
    let f := mixedNormTest E τ L r t w
    let μ := mixedSplitExceptional dF ν w
    Integrable f μ ∧ (∫ p, ‖f p‖ ∂μ) =
      mixedExcludedAbs w (L w hw) (FinitePlace.embedding w.maximalIdeal (t:F)) := by
  intro f μ
  have he : f = mixedExcluded w (L w hw) (FinitePlace.embedding w.maximalIdeal (t:F)) :=
    funext (mixed_test_at_bad E τ L r w hw _)
  have hm : μ = (mixedMeasure w (L w hw)).restrict (({0}ᶜ : Set (fieldAt w)) ×ˢ Set.univ) := by
    unfold μ mixedSplitExceptional
    rw [matchE w hw,Measure.restrict_prod_eq_prod_univ]
    rfl
  rw [hm,he]
  obtain ⟨_,_,_,hb⟩ := mixed_local_bound w (L w hw) (hexc w hw)
  refine ⟨(hb _).1.restrict,?_⟩
  apply mixed_norm_puncture w (mixedMeasure w (L w hw))
  intro b
  simp [mixedExcluded,mixedOriginal,Matrix.det_mul,mixedMatrix_det]

variable [∀ w, SigmaFinite (ν w)]

include inv mass hc in
theorem mixed_good_norm_local (t : Fˣ) (w : P) (hw : w ∉ E) :
    let f := mixedNormTest E τ L r t w
    let μ := mixedSplitPair ν w
    Integrable f μ ∧ (∫ p, ‖f p‖ ∂μ) = mixedGoodAbs ν τ r t w := by
  intro f μ
  have he : f = mixedRegularGood w (τ w)
      (FinitePlace.embedding w.maximalIdeal (t:F)) (mixedPower r w) := by
    funext p
    unfold f mixedNormTest
    rw [mixed_test_at_good E τ L r w hw,finiteTest,if_neg hw,mixedRegularGood,mixedPower]
    split <;> rfl
  rw [he]
  unfold μ mixedSplitPair
  rw [Measure.restrict_prod_eq_prod_univ]
  refine ⟨(mixed_regular_bound w (ν w) (inv w hw) (mass w hw) (τ w) (hc w hw) _ _).1.restrict,?_⟩
  apply mixed_norm_puncture w ((ν w).prod (localHaar w.maximalIdeal))
  intro b
  have hq : 0 < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast zero_lt_one.trans
      (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  rw [mixedRegularGood,sphericalMatrix,if_neg,mul_zero]
  rintro ⟨a,ha,_⟩
  rw [mixedMatrix_det,inv_zero,norm_zero,mul_zero] at ha
  exact (Real.rpow_pos_of_pos hq _).ne' ha.symm

include matchE hexc inv mass hc in
theorem mixed_finite_norm_factors (t : Fˣ) (T : Finset P) (ht : mixedActive E r t ⊆ T)
    (hd : Disjoint T E) :
    let f := mixedNormTest E τ L r t
    let B := Measure.pi fun w : E => mixedSplitExceptional dF ν w.val
    let U := Measure.pi fun w : T => mixedSplitPair ν w.val
    (∫ p : ∀ w : E, fieldAt w.val × fieldAt w.val, ‖∏ w : E, f w.val (p w)‖ ∂B) *
    (∫ p : ∀ w : T, fieldAt w.val × fieldAt w.val, ‖∏ w : T, f w.val (p w)‖ ∂U) =
      mixedFiniteMass E ν τ L r t := by
  intro f B U
  haveI : ∀ w, SigmaFinite (mixedSplitPair ν w) := fun w => by
    unfold mixedSplitPair
    infer_instance
  haveI : ∀ w, SigmaFinite (mixedSplitExceptional dF ν w) := fun w => by
    rw [mixed_split_additive]
    apply Measure.sigmaFinite_of_le (mixedSplitPair ν w)
    intro s
    rw [Measure.smul_apply,smul_eq_mul]
    exact mul_le_of_le_one_left bot_le (different_range dF w).2
  have hp : mixedGoodMass E ν τ r t = ∏ w ∈ T, mixedGoodAbs ν τ r t w := by
    rw [mixed_mass_active E ν τ mass hc]
    exact prod_subset ht fun w h h' => mixed_mass_inactive E ν τ mass hc r t w
      (disjoint_left.mp hd h) h'
  rw [mixedFiniteMass,hp,← Finset.prod_attach T]
  apply congrArg₂ (· * ·)
  · refine (mixed_pi_norm (fun w : E => mixedSplitExceptional dF ν w.val)
      (fun w => f w.val)).trans (prod_congr rfl ?_)
    exact fun w _ => (mixed_bad_norm_local E τ L ν r matchE hexc t w.val w.property).2
  refine (mixed_pi_norm (fun w : T => mixedSplitPair ν w.val)
      (fun w => f w.val)).trans (prod_congr rfl ?_)
  exact fun w _ => (mixed_good_norm_local E τ L ν r inv mass hc t w.val
    (disjoint_left.mp hd w.property)).2

end QuadraticTwists.Hilbert.Hecke
