import HilbertMixedArchIntegral
import HilbertMixedGoodSupport
import HilbertMixedBadIntegral

/-! §25. Finite stages on the nonexceptional primes. The finite
stage includes all nontrivial factors for the specified orbit. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F

open scoped ENNReal
section Place
variable (w : FinitePlace F) (ν : Measure (fieldAt w))
local notation "K" => fieldAt w

def mixedGoodMeasure :=
  (ν.restrict ({0}ᶜ : Set K)).prod (localHaar w.maximalIdeal)

theorem mixed_good_sigma
    (inv : ∀ a : K, a ≠ 0 → MeasurePreserving (fun z => a*z) ν ν)
    (mass : ν (unitShell w) = 1) : SigmaFinite (mixedGoodMeasure w ν) := by
  let S := fun k : ℤ => insert (0:K) (mixedRadialShell w k)
  have hm : MeasurableSet ({0}ᶜ : Set K) := (measurableSet_singleton _).compl
  haveI : SigmaFinite (ν.restrict ({0}ᶜ : Set K)) := by
    apply Measure.sigmaFinite_of_countable (Set.countable_range S)
    · rintro _ ⟨k,rfl⟩
      rw [Measure.restrict_apply' hm]
      have hsub : S k ∩ ({0}ᶜ : Set K) ⊆ mixedRadialShell w k := by
        rintro z ⟨hz,hn⟩
        exact (Set.mem_insert_iff.mp hz).resolve_left hn
      exact (measure_mono hsub).trans_lt ((mixed_radial_mass w ν inv mass k).trans_lt ENNReal.one_lt_top)
    rw [Set.sUnion_range]
    apply Set.eq_univ_of_forall
    intro z
    by_cases hz : z = 0
    · exact Set.mem_iUnion.mpr ⟨0,by simp [S,hz]⟩
    have ha : z ∈ ⋃ k, mixedRadialShell w k := by
      rw [(mixed_radial_shells w).2.2]
      exact hz
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨k,Set.mem_insert_of_mem _ hk⟩
  unfold mixedGoodMeasure
  infer_instance

theorem mixed_good_restrict [SFinite ν] (f : K × K → ℂ)
    (h : Integrable f (ν.prod (localHaar w.maximalIdeal))) (hz : ∀ b, f (0,b) = 0) :
    Integrable f (mixedGoodMeasure w ν) ∧
    (∫ p, f p ∂mixedGoodMeasure w ν) = ∫ p, f p ∂ν.prod (localHaar w.maximalIdeal) := by
  rw [mixedGoodMeasure,Measure.restrict_prod_eq_prod_univ]
  refine ⟨h.restrict,?_⟩
  have hm : MeasurableSet (({0}ᶜ : Set K) ×ˢ (Set.univ : Set K)) :=
    (measurableSet_singleton _).compl.prod MeasurableSet.univ
  rw [← integral_indicator hm]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall ?_
  rintro ⟨z,u⟩
  by_cases h0 : z = 0 <;> simp [Set.indicator,h0,hz]
end Place
variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
  (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
variable (ν : ∀ w : FinitePlace F, Measure (fieldAt w))

variable {S : Set (Ideal (𝓞 F))} {K : ℝ} (r : Places S K → ℕ)
  [∀ w, SFinite (ν w)]
  (inv : ∀ w ∉ E, ∀ a : fieldAt w, a ≠ 0 → MeasurePreserving (fun z => a*z) (ν w) (ν w))
  (mass : ∀ w ∉ E, ν w (unitShell w) = 1)
  (hc : ∀ w ∉ E, BallConductor (F:=F) w (τ w) 0)
include inv mass hc

theorem mixed_good_stage_factor (δ : Option F) (w : P) (hw : w ∉ E) :
    let f := mixedTestAt E τ L r w (δ.map (FinitePlace.embedding w.maximalIdeal))
    Integrable f (mixedGoodMeasure w (ν w)) ∧
      (∫ p, f p ∂mixedGoodMeasure w (ν w)) = mixedGoodTerm E τ L ν r δ w := by
  intro f
  let t := δ.map (FinitePlace.embedding w.maximalIdeal)
  have he (p) : f p = τ w p.2 * sphericalMatrix w (mixedPower r w) (mixedMatrix p.1 t p.2) := by
    unfold f
    rw [mixed_test_at_good E τ L r w hw,finiteTest,if_neg hw,mixedPower]
    split <;> rfl
  rw [mixedGoodTerm,if_neg hw]
  apply mixed_good_restrict
  · rw [funext he]
    cases t with
    | none => exact (mixed_good_integral w (ν w) (inv w hw) (mass w hw) (τ w) (hc w hw) _).1
    | some a => exact (mixed_regular_bound w (ν w) (inv w hw) (mass w hw) (τ w) (hc w hw) a _).1
  intro b
  have hq : 0 < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast zero_lt_one.trans
      (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  rw [he,sphericalMatrix,if_neg,mul_zero]
  rintro ⟨a,ha,_⟩
  rw [mixedMatrix_det,inv_zero,norm_zero,mul_zero] at ha
  exact (Real.rpow_pos_of_pos hq _).ne' ha.symm

theorem mixed_good_stages (δ : Option F) :
    ∃ T₀ : Finset P, Disjoint T₀ E ∧ ∀ T : Finset P, T₀ ⊆ T → Disjoint T E →
      let μ := Measure.pi fun w : T => mixedGoodMeasure w.val (ν w.val)
      let g := fun p : ∀ w : T, fieldAt w.val × fieldAt w.val =>
        ∏ w : T, mixedTestAt E τ L r w.val (δ.map (FinitePlace.embedding w.val.maximalIdeal)) (p w)
      Integrable g μ ∧ (∫ p, g p ∂μ) = ∏ᶠ w, mixedGoodTerm E τ L ν r δ w := by
  have hs := mixed_good_term_support E τ L ν r inv mass hc δ
  refine ⟨hs.toFinset,Finset.disjoint_left.mpr ?_,?_⟩
  · intro w hw he
    have h := hs.mem_toFinset.mp hw
    exact h (by rw [mixedGoodTerm,if_pos he])
  intro T hT hd μ g
  have hw (w : T) : w.val ∉ E := Finset.disjoint_left.mp hd w.property
  let m := fun w : T => mixedGoodMeasure w.val (ν w.val)
  haveI : ∀ w, SigmaFinite (m w) :=
    fun w => mixed_good_sigma w.val (ν w.val) (inv w.val (hw w)) (mass w.val (hw w))
  have hi (w : T) := mixed_good_stage_factor E τ L ν r inv mass hc δ w.val (hw w)
  have h := mixed_pi_integral m
    (fun w => mixedTestAt E τ L r w.val (δ.map (FinitePlace.embedding w.val.maximalIdeal)))
    (fun w => (hi w).1)
  refine ⟨h.1,h.2.trans ?_⟩
  have hsub : Function.mulSupport (mixedGoodTerm E τ L ν r δ) ⊆ (T : Set P) :=
    fun w ha => hT (hs.mem_toFinset.mpr ha)
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub,← Finset.prod_attach T]
  exact prod_congr rfl fun w _ => (hi w).2

/-- The full finite stage equals the cell value for every sufficiently
large finite set of good places. The threshold may depend on δ. -/
theorem mixed_cell_stages [IsTotallyReal F]
    (hexc : ∀ w ∈ E, BallConductor (F:=F) w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (n : InfinitePlace F → ℕ) (hn : ∀ j, 3 ≤ n j) (he : ∀ j, Even (n j+1)) (δ : Option F) :
    ∃ T₀ : Finset P, Disjoint T₀ E ∧ ∀ T : Finset P, T₀ ⊆ T → Disjoint T E →
      let μ := Measure.pi fun w : E => mixedPunctured w.val (L w.val w.property)
      let η := Measure.pi fun w : T => mixedGoodMeasure w.val (ν w.val)
      let ρ := Measure.pi fun _ : InfinitePlace F => (volume : Measure ℝ).prod volume
      let g := fun p : ∀ w : T, fieldAt w.val × fieldAt w.val =>
        ∏ w : T, mixedTestAt E τ L r w.val (δ.map (FinitePlace.embedding w.val.maximalIdeal)) (p w)
      let f := fun p : ((∀ w : E, fieldAt w.val × fieldAt w.val) × (∀ w : T, fieldAt w.val × fieldAt w.val)) × (InfinitePlace F → ℝ × ℝ) => mixedBadJoint E τ L r δ p.1.1 * g p.1.2 * mixedArchJoint n δ p.2
      Integrable f ((μ.prod η).prod ρ) ∧
        (∫ p, f p ∂(μ.prod η).prod ρ) = mixedCellValue E τ L ν n r δ := by
  obtain ⟨T₀,hd,ht⟩ := mixed_good_stages E τ L ν r inv mass hc δ
  refine ⟨T₀,hd,?_⟩
  intro T hT hE μ η ρ g f
  haveI : ∀ w : T, SigmaFinite (mixedGoodMeasure w.val (ν w.val)) := fun w =>
    mixed_good_sigma w.val (ν w.val) (inv w.val (disjoint_left.mp hE w.property))
      (mass w.val (disjoint_left.mp hE w.property))
  haveI : ∀ w : E, SigmaFinite (mixedPunctured w.val (L w.val w.property)) :=
    fun w => mixed_punctured_sigma w.val (L w.val w.property)
  have ha := mixed_arch_integral n hn he δ
  have hb := mixed_bad_integral E τ L r hexc δ
  have hg := ht T hT hE
  refine ⟨(hb.1.mul_prod hg.1).mul_prod ha.1,?_⟩
  have h1 := integral_prod_mul (μ := μ) (ν := η) (mixedBadJoint E τ L r δ) g
  have h2 := integral_prod_mul (μ := μ.prod η) (ν := ρ)
    (fun p => mixedBadJoint E τ L r δ p.1 * g p.2) (mixedArchJoint n δ)
  exact h2.trans (congrArg₂ (· * ·) (h1.trans (congrArg₂ (· * ·) hb.2 hg.2)) ha.2)

end QuadraticTwists.Hilbert.Hecke
