import HilbertLineHaar

/-! §25. Exact line tensor identity. Integrability of the upper
orbital has already been established independently of factorization. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset
open scoped Classical ENNReal
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
attribute [local instance] adelicMeas adelicBorel localMeas localBorel localProper hHaar
variable (T : Finset (FinitePlace F))

def linePacket (f : ∀ w : P, fieldAt w → ℂ) (g : V → ℝ → ℂ)
    (z : (∀ w : T, fieldAt w.val) × (V → ℝ)) : ℂ :=
  (∏ w : T, f w.val (z.1 w)) * ∏ j, g j (z.2 j)

omit [IsTotallyReal F] in
theorem line_product (f : ∀ w : P, fieldAt w → ℂ) (g : V → ℝ → ℂ) :
    (∫ z, linePacket T f g z ∂lineHaar T) =
      (∏ w ∈ T, ∫ x, f w x ∂localHaar w.maximalIdeal) * ∏ j, ∫ x, g j x := by
  letI : ∀ w : T, MeasureSpace (fieldAt w.val) :=
    fun w => ⟨localHaar w.val.maximalIdeal⟩
  letI : ∀ w : T, SigmaFinite (volume : Measure (fieldAt w.val)) :=
    fun w => inferInstanceAs (SigmaFinite (localHaar w.val.maximalIdeal))
  have he : (∫ z, linePacket T f g z ∂lineHaar T) =
       (∫ z : ∀ w : T, fieldAt w.val, ∏ w : T, f w.val (z w)) *
       (∫ z : V → ℝ, ∏ j, g j (z j)) :=
    integral_prod_mul (fun z : ∀ w : T, fieldAt w.val => ∏ w : T, f w.val (z w))
      (fun z : V → ℝ => ∏ j, g j (z j))
  rw [he,integral_fintype_prod_eq_prod T (E:=fun w : T => fieldAt w.val) (fun w => f w.val),
    integral_fintype_prod_eq_prod V g,← prod_coe_sort T (fun w : P => ∫ x, f w x ∂localHaar w.maximalIdeal)]
  rfl

theorem line_integral (μ : Measure A) [μ.IsAddHaarMeasure]
    (f : ∀ w : P, fieldAt w → ℂ) (g : V → ℝ → ℂ)
    (hf : ∀ w ∈ T, Measurable (f w)) (hg : ∀ j, Measurable (g j)) :
    (∫ x, (cylinder T : Set A).indicator (fun z => linePacket T f g (lineProj T z)) x ∂μ) =
      ((μ (stdBox F)).toReal:ℂ) * ((∏ w ∈ T, ∫ x, f w x ∂localHaar w.maximalIdeal) *
        ∏ j, ∫ x, g j x) := by
  have hm : Measurable (linePacket T f g) :=
    (Finset.measurable_prod _ (fun w _ =>
      (hf w.val w.property).comp ((measurable_pi_apply w).comp measurable_fst))).mul
      (Finset.measurable_prod _ (fun j _ =>
        (hg j).comp ((measurable_pi_apply j).comp measurable_snd)))
  have hp := line_projection T μ
  rw [integral_indicator (cylinder_open T).measurableSet,
    ← integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable,
    hp.map_eq,integral_smul_measure,Complex.real_smul,line_product]

end QuadraticTwists.Hilbert.Hecke
