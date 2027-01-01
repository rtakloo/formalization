import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Data.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.RingTheory.Complex

/-! Proposition 13.1, local measures. Fourier inversion at the archimedean places for the
character exp(-2πi Tr(x)). The self-dual additive Haar measure is Lebesgue measure on the
real line and twice planar Lebesgue measure on the complex plane. -/
namespace Manin
open MeasureTheory Complex
open scoped FourierTransform NNReal ENNReal ComplexConjugate RealInnerProductSpace

/-- The character x ↦ exp(-2πi x) of the real line. -/
noncomputable def homLocalRealCharacter : AddChar ℝ Circle where
  toFun := fun x => 𝐞 (-x)
  map_zero_eq_one' := by rw [neg_zero, AddChar.map_zero_eq_one]
  map_add_eq_mul' := fun x y => by rw [neg_add, AddChar.map_add_eq_mul]

/-- The character z ↦ exp(-2πi (z + conj z)) of the complex plane. -/
noncomputable def homLocalComplexCharacter : AddChar ℂ Circle where
  toFun := fun z => 𝐞 (-(z + conj z).re)
  map_zero_eq_one' := by
    rw [map_zero, add_zero, zero_re, neg_zero, AddChar.map_zero_eq_one]
  map_add_eq_mul' := fun x y => by
    rw [← AddChar.map_add_eq_mul, map_add, add_add_add_comm, add_re, neg_add]

/-- The value of the real character. -/
theorem hom_local_real_character_apply (x : ℝ) : homLocalRealCharacter x = 𝐞 (-x) := rfl

/-- The complex character is exp(-2πi) at the trace from ℂ to ℝ, which is 2 Re(z). -/
theorem hom_local_complex_character_apply (z : ℂ) :
    homLocalComplexCharacter z = 𝐞 (-(Algebra.trace ℝ ℂ z)) := by
  change 𝐞 (-(z + conj z).re) = _
  rw [Algebra.trace_complex_apply, add_re, conj_re, two_mul]

/-- Fourier inversion for two inverse transforms on a real inner product space. -/
theorem hom_local_inverse_twice {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] {f : V → ℂ}
    (hf : Continuous f) (hi : Integrable f) (hF : Integrable (𝓕⁻ f)) (x : V) :
    𝓕⁻ (𝓕⁻ f) x = f (-x) := by
  have h : 𝓕⁻ f = 𝓕 fun y => f (-y) := Real.fourierIntegralInv_eq_fourierIntegral_comp_neg f
  rw [h] at hF ⊢
  exact congrFun ((hf.comp continuous_neg).fourier_inversion hi.comp_neg hF) x

/-- The transform at a real place, for a multiple of Lebesgue measure. -/
theorem hom_local_real_transform (c : ℝ≥0) (f : ℝ → ℂ) (w : ℝ) :
    Fourier.fourierIntegral homLocalRealCharacter (c • volume) f w = c • 𝓕⁻ f w := by
  rw [Fourier.fourierIntegral_def, integral_smul_nnreal_measure, Real.fourierIntegralInv_eq]
  congr 2
  ext v
  have h : ⟪v, w⟫ = v * w := by
    rw [real_inner_comm]
    rfl
  rw [hom_local_real_character_apply, neg_neg, h]

/-- The transform at a complex place, for a multiple of planar Lebesgue measure. The trace
pairing of v and w is the real inner product of v with 2 conj(w). -/
theorem hom_local_complex_transform (c : ℝ≥0) (f : ℂ → ℂ) (w : ℂ) :
    Fourier.fourierIntegral homLocalComplexCharacter (c • volume) f w =
      c • 𝓕⁻ f ((2 : ℝ) • conj w) := by
  rw [Fourier.fourierIntegral_def, integral_smul_nnreal_measure, Real.fourierIntegralInv_eq]
  congr 2
  ext v
  have h : ⟪v, (2 : ℝ) • conj w⟫ = Algebra.trace ℝ ℂ (v * w) := by
    rw [Algebra.trace_complex_apply, inner_smul_right, Complex.inner, ← map_mul, conj_re,
      mul_comm w v]
  rw [hom_local_complex_character_apply, map_neg (Algebra.trace ℝ ℂ), neg_neg, h]

/-- The double transform at a real place for c times Lebesgue measure is c ^ 2 f(-x). -/
theorem hom_local_real_double (c : ℝ≥0) {f : ℝ → ℂ} (hf : Continuous f)
    (hi : Integrable f) (hF : Integrable (𝓕⁻ f)) (x : ℝ) :
    Fourier.fourierIntegral homLocalRealCharacter (c • volume)
      (Fourier.fourierIntegral homLocalRealCharacter (c • volume) f) x =
        ((c : ℝ) ^ 2 : ℝ) * f (-x) := by
  have h : Fourier.fourierIntegral homLocalRealCharacter (c • volume) f =
      (c : ℂ) • 𝓕⁻ f := by
    ext w
    rw [hom_local_real_transform, Pi.smul_apply, NNReal.smul_def, Complex.real_smul,
      smul_eq_mul]
  rw [hom_local_real_transform, h, Real.fourierIntegralInv,
    VectorFourier.fourierIntegral_const_smul, Pi.smul_apply]
  change c • ((c : ℂ) • 𝓕⁻ (𝓕⁻ f) x) = _
  rw [hom_local_inverse_twice hf hi hF, NNReal.smul_def, Complex.real_smul, smul_eq_mul]
  push_cast
  ring

/-- The change of variables u = 2 conj(w) in the plane, which has Jacobian four. -/
theorem hom_local_complex_change (g : ℂ → ℂ) (x : ℂ) :
    𝓕⁻ (fun w => g ((2 : ℝ) • conj w)) ((2 : ℝ) • conj x) = (4 : ℂ)⁻¹ * 𝓕⁻ g x := by
  have h1 := Real.fourierIntegralInv_comp_linearIsometry conjLIE g (conj x)
  have h2 : conjLIE (conj x) = x := by rw [conjLIE_apply, conj_conj]
  rw [h2] at h1
  rw [← h1, Real.fourierIntegralInv_eq, Real.fourierIntegralInv_eq]
  have h3 := Measure.integral_comp_smul (volume : Measure ℂ)
    (fun u : ℂ => 𝐞 ⟪u, conj x⟫ • (g ∘ conjLIE) u) (2 : ℝ)
  rw [Complex.finrank_real_complex] at h3
  have h4 : |((2 : ℝ) ^ 2)⁻¹| = (4 : ℝ)⁻¹ := by norm_num
  rw [h4, Complex.real_smul] at h3
  push_cast at h3
  rw [← h3]
  congr 1
  ext w
  rw [inner_smul_left, inner_smul_right, Function.comp_apply, conjLIE_apply]
  congr 3
  rw [Complex.real_smul, Complex.real_smul, map_mul, conj_ofReal]

/-- The double transform at a complex place for c times planar Lebesgue measure is
c ^ 2 / 4 times f(-x). -/
theorem hom_local_complex_double (c : ℝ≥0) {f : ℂ → ℂ} (hf : Continuous f)
    (hi : Integrable f) (hF : Integrable (𝓕⁻ f)) (x : ℂ) :
    Fourier.fourierIntegral homLocalComplexCharacter (c • volume)
      (Fourier.fourierIntegral homLocalComplexCharacter (c • volume) f) x =
        ((c : ℝ) ^ 2 / 4 : ℝ) * f (-x) := by
  have h : Fourier.fourierIntegral homLocalComplexCharacter (c • volume) f =
      (c : ℂ) • fun w => 𝓕⁻ f ((2 : ℝ) • conj w) := by
    ext w
    rw [hom_local_complex_transform, Pi.smul_apply, NNReal.smul_def, Complex.real_smul,
      smul_eq_mul]
  rw [hom_local_complex_transform, h, Real.fourierIntegralInv,
    VectorFourier.fourierIntegral_const_smul, Pi.smul_apply]
  change c • ((c : ℂ) • 𝓕⁻ (fun w => 𝓕⁻ f ((2 : ℝ) • conj w)) ((2 : ℝ) • conj x)) = _
  rw [hom_local_complex_change, hom_local_inverse_twice hf hi hF, NNReal.smul_def,
    Complex.real_smul, smul_eq_mul]
  push_cast
  ring

/-- Integrability of the transform at a real place. -/
theorem hom_local_real_integrable {c : ℝ≥0} (hc : c ≠ 0) (f : ℝ → ℂ) :
    Integrable (Fourier.fourierIntegral homLocalRealCharacter (c • volume) f) (c • volume) ↔
      Integrable (𝓕⁻ f) := by
  have h : Fourier.fourierIntegral homLocalRealCharacter (c • volume) f =
      fun w => (c : ℂ) * 𝓕⁻ f w := by
    ext w
    rw [hom_local_real_transform, NNReal.smul_def, Complex.real_smul]
  have hc' : IsUnit (c : ℂ) := by simpa using hc
  refine (integrable_smul_measure (ENNReal.coe_ne_zero.mpr hc) ENNReal.coe_ne_top).trans ?_
  rw [h, integrable_const_mul_iff hc']

/-- Integrability of the transform at a complex place. -/
theorem hom_local_complex_integrable {c : ℝ≥0} (hc : c ≠ 0) (f : ℂ → ℂ) :
    Integrable (Fourier.fourierIntegral homLocalComplexCharacter (c • volume) f) (c • volume) ↔
      Integrable (𝓕⁻ f) := by
  have h : Fourier.fourierIntegral homLocalComplexCharacter (c • volume) f =
      fun w => (c : ℂ) * 𝓕⁻ f ((2 : ℝ) • conjLIE w) := by
    ext w
    rw [hom_local_complex_transform, NNReal.smul_def, Complex.real_smul]
    rfl
  have hc' : IsUnit (c : ℂ) := by simpa using hc
  refine (integrable_smul_measure (ENNReal.coe_ne_zero.mpr hc) ENNReal.coe_ne_top).trans ?_
  rw [h, integrable_const_mul_iff hc', ← integrable_comp_smul_iff volume (𝓕⁻ f)
    (two_ne_zero' ℝ)]
  exact conjLIE.measurePreserving.integrable_comp_emb
    conjLIE.toHomeomorph.measurableEmbedding (g := fun u => 𝓕⁻ f ((2 : ℝ) • u))

/-- At a real place, inversion for one test function with a nonzero value forces the scalar
in front of Lebesgue measure to be one. -/
theorem hom_local_real_test {c : ℝ≥0} {f : ℝ → ℂ} (hf : Continuous f) (hi : Integrable f)
    (hF : Integrable (𝓕⁻ f)) {x : ℝ} (hx : f (-x) ≠ 0)
    (h : Fourier.fourierIntegral homLocalRealCharacter (c • volume)
      (Fourier.fourierIntegral homLocalRealCharacter (c • volume) f) x = f (-x)) : c = 1 := by
  rw [hom_local_real_double c hf hi hF, mul_eq_right₀ hx] at h
  have h1 : (c : ℝ) ^ 2 = 1 := by exact_mod_cast h
  exact_mod_cast (pow_eq_one_iff_of_nonneg c.coe_nonneg two_ne_zero).mp h1

/-- At a complex place, inversion for one test function with a nonzero value forces the scalar
in front of planar Lebesgue measure to be two. -/
theorem hom_local_complex_test {c : ℝ≥0} {f : ℂ → ℂ} (hf : Continuous f) (hi : Integrable f)
    (hF : Integrable (𝓕⁻ f)) {x : ℂ} (hx : f (-x) ≠ 0)
    (h : Fourier.fourierIntegral homLocalComplexCharacter (c • volume)
      (Fourier.fourierIntegral homLocalComplexCharacter (c • volume) f) x = f (-x)) :
    c = 2 := by
  rw [hom_local_complex_double c hf hi hF, mul_eq_right₀ hx] at h
  have h1 : (c : ℝ) ^ 2 / 4 = 1 := by exact_mod_cast h
  have h2 : (c : ℝ) = 2 := by
    have h3 := c.coe_nonneg
    nlinarith
  exact_mod_cast h2

/-- A Gaussian is a test function with nonzero values. -/
theorem hom_local_gaussian (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] : ∃ f : V → ℂ,
      Continuous f ∧ Integrable f ∧ Integrable (𝓕⁻ f) ∧ f 0 ≠ 0 := by
  have hg {b : ℂ} (hb : 0 < b.re) : Integrable fun v : V => cexp (-b * (‖v‖ : ℂ) ^ 2) := by
    simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb 0 (0 : V)
  have h1 : 0 < (1 : ℂ).re := by rw [one_re]; exact one_pos
  refine ⟨fun v => cexp (-1 * (‖v‖ : ℂ) ^ 2), by fun_prop, hg h1, ?_, exp_ne_zero _⟩
  have h2 : 0 < ((Real.pi : ℂ) ^ 2).re := by
    rw [← ofReal_pow, ofReal_re]
    positivity
  refine ((hg h2).const_mul ((Real.pi / 1 : ℂ) ^ (Module.finrank ℝ V / 2 : ℂ))).congr
    (Filter.Eventually.of_forall fun w => ?_)
  rw [Real.fourierIntegralInv_eq_fourierIntegral_neg]
  have h3 := fourierIntegral_gaussian_innerProductSpace h1 (-w)
  rw [norm_neg] at h3
  simp only [div_one] at h3 ⊢
  exact h3.symm

/-- Lebesgue measure is the only self-dual additive Haar measure on the real line, for
continuous integrable functions with integrable transform. -/
theorem hom_local_real_self_dual_iff (μ : Measure ℝ) [μ.IsAddHaarMeasure] :
    (∀ f : ℝ → ℂ, Continuous f → Integrable f μ →
      Integrable (Fourier.fourierIntegral homLocalRealCharacter μ f) μ → ∀ x,
        Fourier.fourierIntegral homLocalRealCharacter μ
          (Fourier.fourierIntegral homLocalRealCharacter μ f) x = f (-x)) ↔ μ = volume := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, μ = c • volume :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul μ volume⟩
  have h0 : c ≠ 0 := by
    rintro rfl
    refine isOpen_univ.measure_ne_zero μ Set.univ_nonempty ?_
    rw [hc, zero_smul, Measure.coe_zero, Pi.zero_apply]
  have hint (f : ℝ → ℂ) : Integrable f (c • (volume : Measure ℝ)) ↔ Integrable f :=
    integrable_smul_measure (ENNReal.coe_ne_zero.mpr h0) ENNReal.coe_ne_top
  rw [hc]
  constructor
  · intro h
    obtain ⟨f, hf, hi, hF, hf0⟩ := hom_local_gaussian ℝ
    have h1 := h f hf ((hint f).mpr hi) ((hom_local_real_integrable h0 f).mpr hF) 0
    rw [hom_local_real_test hf hi hF (by rwa [neg_zero]) h1, one_smul]
  · intro h f hf hi hF x
    have h1 : c = 1 := by
      have h2 := congrArg (fun m : Measure ℝ => m (Set.Icc 0 1)) h
      simpa [Measure.smul_apply, ENNReal.smul_def] using h2
    rw [hom_local_real_double c hf ((hint f).mp hi) ((hom_local_real_integrable h0 f).mp hF),
      h1, NNReal.coe_one, one_pow, ofReal_one, one_mul]

/-- Twice planar Lebesgue measure is the only self-dual additive Haar measure on the complex
plane, for continuous integrable functions with integrable transform. -/
theorem hom_local_complex_self_dual_iff (μ : Measure ℂ) [μ.IsAddHaarMeasure] :
    (∀ f : ℂ → ℂ, Continuous f → Integrable f μ →
      Integrable (Fourier.fourierIntegral homLocalComplexCharacter μ f) μ → ∀ x,
        Fourier.fourierIntegral homLocalComplexCharacter μ
          (Fourier.fourierIntegral homLocalComplexCharacter μ f) x = f (-x)) ↔
      μ = (2 : ℝ≥0∞) • volume := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, μ = c • volume :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul μ volume⟩
  have h0 : c ≠ 0 := by
    rintro rfl
    refine isOpen_univ.measure_ne_zero μ Set.univ_nonempty ?_
    rw [hc, zero_smul, Measure.coe_zero, Pi.zero_apply]
  have hint (f : ℂ → ℂ) : Integrable f (c • (volume : Measure ℂ)) ↔ Integrable f :=
    integrable_smul_measure (ENNReal.coe_ne_zero.mpr h0) ENNReal.coe_ne_top
  rw [hc]
  constructor
  · intro h
    obtain ⟨f, hf, hi, hF, hf0⟩ := hom_local_gaussian ℂ
    have h1 := h f hf ((hint f).mpr hi) ((hom_local_complex_integrable h0 f).mpr hF) 0
    rw [hom_local_complex_test hf hi hF (by rwa [neg_zero]) h1]
    rfl
  · intro h f hf hi hF x
    have h1 : c = 2 := by
      have h2 := congrArg (fun m : Measure ℂ => m (Metric.ball 0 1)) h
      have h3 : (volume (Metric.ball (0 : ℂ) 1)) ≠ 0 :=
        (Metric.measure_ball_pos volume _ one_pos).ne'
      have h4 : (volume (Metric.ball (0 : ℂ) 1)) ≠ ∞ := measure_ball_lt_top.ne
      change (c : ℝ≥0∞) * _ = 2 * _ at h2
      exact_mod_cast (ENNReal.mul_left_inj h3 h4).mp h2
    rw [hom_local_complex_double c hf ((hint f).mp hi)
      ((hom_local_complex_integrable h0 f).mp hF), h1]
    norm_num

end Manin
