import HilbertTwistedAxis

/-! §24. Translating the observable along the unipotent axis gives the
positive character, since the period pairs against its conjugate. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
variable {F : Type} [Field F] [NumberField F] [Countable F] [IsTotallyReal F]
local notation "U" => AdeleRing (𝓞 F) F
attribute [local instance] adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
  localMeas localBorel localProper hHaar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2000000

variable (v : InfinitePlace F) (E : Finset (FinitePlace F))
    (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (hc : ∀ w, BallConductor (F:=F) w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (hbad : ∀ w ∉ E, localExponent (differentIdeal ℤ (𝓞 F)) w = 0)
    (ψ : AdeleRing (𝓞 F) F → ℂ)
    (hpψ : ∀ b : F, ψ (algebraMap F (AdeleRing (𝓞 F) F) b) = 1)
    (productψ : ∀ y, ψ y = (∏ᶠ w, τ w (y.2 w.maximalIdeal)) *
      ∏ j, charOne (archCoord j (y.1 j)))
    (μ : Measure (AdeleRing (𝓞 F) F)) [μ.IsAddHaarMeasure]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s μ)

include v hc hbad hpψ productψ axis

theorem twisted_axis_equivariance (f : TraceQuotient F → ℂ) (b : U) :
    (∫ x in s, conj (ψ x) * f (traceAxis E τ L (x+b)) ∂μ) =
      ψ b * ∫ x in s, conj (ψ x) * f (traceAxis E τ L x) ∂μ := by
  have hτ0 (w : FinitePlace F) (hw : w ∉ E) (z) (hz : z ∈ w.maximalIdeal.adicCompletionIntegers F) :
      τ w z = 1 := by
    apply (hc w).trivial
    rw [hbad w hw,pow_zero]
    exact (completion_le _ _).mpr hz
  obtain ⟨_,hn⟩ := product_character v E ψ τ (by simpa using hpψ 0)
    (fun w => (conductor_character w (hc w)).2) hτ0 productψ
  have phase (x : U) : conj (ψ (x + -b)) = ψ b * conj (ψ x) := by
    have he : ψ x = ψ b * ψ (x + -b) := by
      rw [← conductor_add E τ _ hc hbad ψ productψ,add_comm b,add_assoc,neg_add_cancel,add_zero]
    calc
      _ = ψ b * conj (ψ b * ψ (x + -b)) := by
        rw [map_mul,← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,hn]
        simp
      _ = _ := by rw [← he]
  let t := (fun x => x + -b) ⁻¹' s
  have hm := measurePreserving_add_right μ (-b)
  have ht : IsAddFundamentalDomain F t μ :=
    axis.preimage_of_equiv hm.quasiMeasurePreserving Function.bijective_id
      (fun a x => add_assoc (algebraMap F U a) x (-b))
  have he := hm.setIntegral_preimage_emb (MeasurableEquiv.addRight (-b)).measurableEmbedding
    (fun x => conj (ψ x) * f (traceAxis E τ L (x+b))) s
  rw [← he,twisted_axis_independent E τ L hc hbad ψ hpψ productψ μ s axis f t ht,
    ← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [phase,add_assoc,neg_add_cancel,add_zero,mul_assoc]

/-- In the volume-one setting of the WW reduction both sides are
ordinary convergent periods, by this lemma and twisted_axis_integrable. -/
theorem translated_twisted_axis_integrable [μ.Regular] (vol : (μ.restrict s).real Set.univ = 1)
    (f : TraceQuotient F → ℂ) (hf : Continuous f) (b : U) :
    Integrable (fun x => conj (ψ x) * f (traceAxis E τ L (x+b))) (μ.restrict s) := by
  letI : T2Space U := by
    unfold AdeleRing InfiniteAdeleRing IsDedekindDomain.FiniteAdeleRing
    infer_instance
  have hτ := fun w => conductor_character w (hc w)
  have hτ0 (w : FinitePlace F) (hw : w ∉ E) (z) (hz : z ∈ w.maximalIdeal.adicCompletionIntegers F) :
      τ w z = 1 := by
    apply (hc w).trivial
    rw [hbad w hw,pow_zero]
    exact (completion_le _ _).mpr hz
  have hm : Measurable ψ := character_meas E ψ τ (fun w => (hτ w).1) hτ0 productψ place_id
  obtain ⟨_,hn⟩ := product_character v E ψ τ (by simpa using hpψ 0)
    (fun w => (hτ w).2) hτ0 productψ
  have h : Continuous (fun x => f (traceAxis E τ L (x+b))) :=
    (hf.comp (traceAxis_cont E τ L)).comp (continuous_id.add continuous_const)
  have hi := periodic_integrable axis vol (fun a x y => (add_assoc (algebraMap F U a) x y).symm)
    h (fun a x => by
      rw [show (a +ᵥ x) + b = a +ᵥ (x+b) from add_assoc (algebraMap F U a) x b,traceAxis_period])
  apply hi.norm.mono' ((Complex.continuous_conj.measurable.comp hm).mul h.measurable).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by simp [norm_mul,hn]

end QuadraticTwists.Hilbert.Hecke
