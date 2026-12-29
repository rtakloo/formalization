import HilbertMixedPiIntegral

/-! §25. The multiplicative coordinate is restricted to nonzero
elements. There is no hypothesis on a possible atom at zero. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F

open scoped ENNReal
section Local
variable (w : FinitePlace F) {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d)
local notation "K" => fieldAt w

def mixedPunctured : Measure (K × K) :=
  (mixedMeasure w L).restrict (({0}ᶜ : Set K) ×ˢ Set.univ)

theorem mixed_punctured_sigma : SigmaFinite (mixedPunctured w L) := by
  let S := fun k : ℤ => insert (0:K) (mixedRadialShell w k)
  have hm : MeasurableSet ({0}ᶜ : Set K) := (measurableSet_singleton _).compl
  haveI : SigmaFinite (L.P.ν.restrict ({0}ᶜ : Set K)) := by
    apply Measure.sigmaFinite_of_countable (Set.countable_range S)
    · rintro _ ⟨k,rfl⟩
      rw [Measure.restrict_apply' hm]
      have hsub : S k ∩ ({0}ᶜ : Set K) ⊆ mixedRadialShell w k := by
        rintro z ⟨hz,hn⟩
        exact (Set.mem_insert_iff.mp hz).resolve_left hn
      exact (measure_mono hsub).trans_lt ((mixed_radial_mass w L.P.ν L.H.inv
        (mixed_excluded_mass w L) k).trans_lt ENNReal.one_lt_top)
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
  rw [mixedPunctured,mixedMeasure,← Measure.restrict_prod_eq_prod_univ]
  haveI : SigmaFinite (differentScale (fun _ => d) w • localHaar w.maximalIdeal) := by
    apply Measure.sigmaFinite_of_le (localHaar w.maximalIdeal)
    intro s
    rw [Measure.smul_apply,smul_eq_mul]
    exact mul_le_of_le_one_left bot_le (different_range (fun _ => d) w).2
  infer_instance

theorem mixed_punctured_integral (f : K × K → ℂ) (h : Integrable f (mixedMeasure w L))
    (hz : ∀ u, f (0,u) = 0) :
    Integrable f (mixedPunctured w L) ∧
    (∫ p, f p ∂mixedPunctured w L) = ∫ p, f p ∂mixedMeasure w L := by
  refine ⟨h.restrict,?_⟩
  have hm : MeasurableSet (({0}ᶜ : Set K) ×ˢ (Set.univ : Set K)) :=
    (measurableSet_singleton _).compl.prod MeasurableSet.univ
  rw [mixedPunctured,← integral_indicator hm]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall ?_
  rintro ⟨z,u⟩
  by_cases h0 : z = 0 <;> simp [Set.indicator,h0,hz]
end Local

variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
  (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))

variable {S : Set (Ideal (𝓞 F))} {R : ℝ} (r : Places S R → ℕ)

def mixedBadJoint (δ : Option F) (p : ∀ w : E, fieldAt w.val × fieldAt w.val) :=
  ∏ w : E, mixedTestAt E τ L r w.val (δ.map (FinitePlace.embedding w.val.maximalIdeal)) (p w)

theorem mixed_bad_integral
    (hc : ∀ w ∈ E, BallConductor (F:=F) w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (δ : Option F) :
    let μ := Measure.pi fun w : E => mixedPunctured w.val (L w.val w.property)
    Integrable (mixedBadJoint E τ L r δ) μ ∧
    (∫ p, mixedBadJoint E τ L r δ p ∂μ) =
      ∏ w : E, ∫ p, mixedTestAt E τ L r w.val (δ.map (FinitePlace.embedding w.val.maximalIdeal)) p
        ∂mixedMeasure w.val (L w.val w.property) := by
  intro μ
  let f := fun w : E => mixedTestAt E τ L r w.val (δ.map (FinitePlace.embedding w.val.maximalIdeal))
  let ν := fun w : E => mixedPunctured w.val (L w.val w.property)
  haveI : ∀ w, SigmaFinite (ν w) := fun w => mixed_punctured_sigma w.val (L w.val w.property)
  have h (w : E) : Integrable (f w) (ν w) ∧
      (∫ p, f w p ∂ν w) = ∫ p, f w p ∂mixedMeasure w.val (L w.val w.property) := by
    let N := L w.val w.property
    have he : f w = fun p => τ w.val p.2 * mixedOriginal w.val N
        (mixedMatrix p.1 (δ.map (FinitePlace.embedding w.val.maximalIdeal)) p.2 * rowScale N.Δ 1) :=
      funext (mixed_test_at_bad E τ L r w.val w.property _)
    apply mixed_punctured_integral
    · rw [he]
      cases δ with
      | none => exact (mixed_identity_joint w.val N (hc w.val w.property)).1
      | some t =>
        obtain ⟨_,_,_,hb⟩ := mixed_local_bound w.val N (hc w.val w.property)
        exact (hb (FinitePlace.embedding w.val.maximalIdeal t)).1
    intro u
    rw [he]
    simp [mixedOriginal,Matrix.det_mul,mixedMatrix_det]
  have hp := mixed_pi_integral ν f (fun w => (h w).1)
  exact ⟨hp.1,hp.2.trans (prod_congr rfl fun w _ => (h w).2)⟩

end QuadraticTwists.Hilbert.Hecke
