import Manin.HomPeriodApplication

/-! Corollary 14.6 and its use in (15.1) for a complex test function Ψ.

`HomPeriodApplication` treats real periods. Here Ψ is complex. The real and imaginary parts are
separated at three levels: the periods, the mean, and the integrated absolute deviation. The bump,
the box and the orbit weights are the same for both parts.

The section on quotient periods defines 𝒫_z(Ψ; y, a) as the integral of Ψ over the kernel quotient
at any lift of (y, a), for all orbits and all Ψ at once. With it, the only input about limits of
periods is Theorem 14.4 for real test functions.

Theorem 14.4, Lemma 13.3, Lemmas 14.1 and 14.2, the volume bound (3.1), the deletion bound
(Corollary 3.4), Lang's theorem, Chebotarev's theorem and the unfolded formula (15.1) are not proved
here. -/

namespace Manin

open Filter MeasureTheory Set Topology
open scoped ENNReal

variable {O Y G W Z S Pl ι : Type*}

/-! ### Complex periods: the limit and the deviation -/

/-- Separate sequential limits of the real and imaginary parts give the sequential limit of the
absolute deviation, which is a real function with limit zero. -/
theorem hom_complex_limit {act : O → G → Y} {chr : O → G → Z} {iso : Pl → O → Prop}
    {h : S → O → G → ℝ} {P : O → Y → Z → ℂ} {m : ℂ}
    (hr : HomPeriodLimit act chr iso h (fun z y a => (P z y a).re) m.re)
    (hj : HomPeriodLimit act chr iso h (fun z y a => (P z y a).im) m.im) :
    HomPeriodLimit act chr iso h (fun z y a => ‖P z y a - m‖) 0 := by
  intro v z g hz hV
  have h1 := (Complex.continuous_ofReal.tendsto _).comp (hr v z g hz hV)
  have h2 := (Complex.continuous_ofReal.tendsto _).comp (hj v z g hz hV)
  have h3 := h1.add (h2.mul_const Complex.I)
  simp only [Function.comp_def, Complex.re_add_im] at h3
  simpa using (h3.sub_const m).norm

/-- The left side of Corollary 14.6 for complex periods. As in `homPeriodDeviation`, `∫⁻` is the
integral only if P is measurable, and τ ≥ 0 is intended. -/
noncomputable def homComplexDeviation [MeasurableSpace Y] [MeasurableSpace Z] [AddCommGroup W]
    [AddCommGroup Z] (τ : O → ℝ) (act : O → G → Y) (ν : Measure Y) (da : Measure Z)
    (u : Y → W) (P : O → Y → Z → ℂ) (m : ℂ) (B : Set (W × Z)) (t : W × Z) : ℝ≥0∞ :=
  ∑' z, ENNReal.ofReal (τ z) * ∫⁻ y in range (act z), ∫⁻ a,
    B.indicator (fun _ => ‖P z y a - m‖ₑ) ((u y, a) - t) ∂da ∂ν

section Mean

variable [MeasurableSpace Y] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [MeasurableSpace Z] {ν : Measure Y} {da : Measure Z} {u : Y → W}
    {act : O → G → Y} {chr : O → G → Z} {I : Pl → Set Y} {iso : Pl → O → Prop}
    {h : S → O → G → ℝ} {ℓ : S → (W × Z) →L[ℝ] ℝ} {c : S → Y → ℝ} {P : O → Y → Z → ℂ} {m : ℂ}
    {τ : O → ℝ} {B : Set (W × Z)}

omit [NormedSpace ℝ W] [NormedSpace ℝ Z] in
/-- The complex deviation is the real deviation of ‖P − m‖ from zero. -/
theorem hom_complex_deviation_norm (t : W × Z) :
    homPeriodDeviation τ act ν da u (fun z y a => ‖P z y a - m‖) 0 B t =
      homComplexDeviation τ act ν da u P m B t := by
  simp only [homPeriodDeviation, homComplexDeviation, sub_zero, enorm_norm]

omit [NormedSpace ℝ W] [NormedSpace ℝ Z] in
/-- For a real period and a real mean the complex deviation is the one of `hom_period_mean`. -/
theorem hom_complex_deviation_ofReal (P : O → Y → Z → ℝ) (m : ℝ) (t : W × Z) :
    homComplexDeviation τ act ν da u (fun z y a => (P z y a : ℂ)) m B t =
      homPeriodDeviation τ act ν da u P m B t := by
  have he (x : ℝ) : ‖(x : ℂ) - m‖ₑ = ‖x - m‖ₑ := by
    rw [← Complex.ofReal_sub, ← ofReal_norm_eq_enorm, Complex.norm_real, ofReal_norm_eq_enorm]
  simp only [homPeriodDeviation, homComplexDeviation, he]

omit [NormedSpace ℝ W] [NormedSpace ℝ Z] in
/-- The deviations of the two parts are at most the complex deviation. -/
theorem hom_complex_deviation_ge (t : W × Z) :
    homPeriodDeviation τ act ν da u (fun z y a => (P z y a).re) m.re B t ≤
        homComplexDeviation τ act ν da u P m B t ∧
      homPeriodDeviation τ act ν da u (fun z y a => (P z y a).im) m.im B t ≤
        homComplexDeviation τ act ν da u P m B t := by
  have hm {x : ℝ} {w : ℂ} (hx : |x| ≤ ‖w‖) : ‖x‖ₑ ≤ ‖w‖ₑ := by
    rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_le_ofReal hx
  constructor <;>
  · refine ENNReal.tsum_le_tsum fun z => mul_le_mul_left' (lintegral_mono fun y =>
      lintegral_mono fun a => indicator_le_indicator ?_) _
    first
    | exact hm (by simpa using Complex.abs_re_le_norm (P z y a - m))
    | exact hm (by simpa using Complex.abs_im_le_norm (P z y a - m))

omit [NormedSpace ℝ W] [NormedSpace ℝ Z] in
/-- The complex deviation is at most the sum of the deviations of the two parts. Here the periods
must be measurable, since lower integrals are not subadditive. -/
theorem hom_complex_deviation_le [MeasurableSpace W] [BorelSpace W] [BorelSpace Z]
    [SecondCountableTopology W] [SecondCountableTopology Z] [SFinite da] (hu : Measurable u)
    (hB : MeasurableSet B) (hP : ∀ z, Measurable (Function.uncurry (P z))) (t : W × Z) :
    homComplexDeviation τ act ν da u P m B t ≤
      homPeriodDeviation τ act ν da u (fun z y a => (P z y a).re) m.re B t +
        homPeriodDeviation τ act ν da u (fun z y a => (P z y a).im) m.im B t := by
  have hmr (z : O) : Measurable (Function.uncurry fun (y : Y) (a : Z) =>
      B.indicator (fun _ => ‖(P z y a).re - m.re‖ₑ) ((u y, a) - t)) := by
    have h1 : Measurable fun p : Y × Z => (u p.1, p.2) - t :=
      ((hu.comp measurable_fst).prodMk measurable_snd).sub_const t
    exact ((Complex.measurable_re.comp (hP z)).sub_const m.re).enorm.indicator (h1 hB)
  have hle (z : O) (y : Y) (a : Z) :
      B.indicator (fun _ => ‖P z y a - m‖ₑ) ((u y, a) - t) ≤
        B.indicator (fun _ => ‖(P z y a).re - m.re‖ₑ) ((u y, a) - t) +
          B.indicator (fun _ => ‖(P z y a).im - m.im‖ₑ) ((u y, a) - t) := by
    by_cases hx : (u y, a) - t ∈ B
    · simp only [indicator_of_mem hx]
      rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm,
        ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by simpa using Complex.norm_le_abs_re_add_abs_im (P z y a - m))
    · simp [indicator_of_not_mem hx]
  rw [homComplexDeviation, homPeriodDeviation, homPeriodDeviation, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun z => ?_
  have hq : Measurable fun y => ∫⁻ a, B.indicator (fun _ => ‖(P z y a).re - m.re‖ₑ)
      ((u y, a) - t) ∂da := (hmr z).lintegral_prod_right'
  rw [← mul_add, ← lintegral_add_left hq]
  refine mul_le_mul_left' (lintegral_mono fun y => ?_) _
  refine (lintegral_mono (hle z y)).trans_eq ?_
  exact lintegral_add_left ((hmr z).comp measurable_prodMk_left) _

omit [NormedSpace ℝ W] [NormedSpace ℝ Z] in
/-- For measurable periods, Corollary 14.6 for P is equivalent to the corollary for both parts. -/
theorem hom_complex_deviation_iff [MeasurableSpace W] [BorelSpace W] [BorelSpace Z]
    [SecondCountableTopology W] [SecondCountableTopology Z] [SFinite da] (hu : Measurable u)
    (hB : MeasurableSet B) (hP : ∀ z, Measurable (Function.uncurry (P z))) {l : Filter ι}
    {t : ι → W × Z} :
    Tendsto (fun i => homComplexDeviation τ act ν da u P m B (t i)) l (𝓝 0) ↔
      Tendsto (fun i =>
          homPeriodDeviation τ act ν da u (fun z y a => (P z y a).re) m.re B (t i)) l (𝓝 0) ∧
        Tendsto (fun i =>
          homPeriodDeviation τ act ν da u (fun z y a => (P z y a).im) m.im B (t i)) l (𝓝 0) := by
  refine ⟨fun ht => ⟨?_, ?_⟩, fun ht => ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le _)
      fun i => (hom_complex_deviation_ge (t i)).1
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le _)
      fun i => (hom_complex_deviation_ge (t i)).2
  · have hs := ht.1.add ht.2
    rw [add_zero] at hs
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => zero_le _)
      fun i => hom_complex_deviation_le hu hB hP (t i)

variable [MeasurableSpace W] [BorelSpace W] [BorelSpace Z] [da.IsAddHaarMeasure]

/-- Corollary 14.6 for complex periods, from separate sequential limits of the two parts at a fixed
place. No measurability of P is used: the deviation is the real deviation of ‖P − m‖. -/
theorem hom_complex_mean [Finite S] [Countable O] [ProperSpace Z]
    (hi : HomPeriodInputs ν u act chr I iso h ℓ c)
    (hr : HomPeriodLimit act chr iso h (fun z y a => (P z y a).re) m.re)
    (hj : HomPeriodLimit act chr iso h (fun z y a => (P z y a).im) m.im)
    (hb : VolumeBoxBound ν u) (hu : Measurable u) {N : ℝ≥0∞} (hN' : N ≠ ⊤)
    (hN : ∀ y, ∑' z, (range (act z)).indicator (fun _ => ENNReal.ofReal (τ z)) y ≤ N)
    {C : ℝ} (hC : ∀ z g, ‖P z (act z g) (chr z g)‖ ≤ C) (hB : Bornology.IsBounded B)
    {l : Filter ι} {t : ι → W × Z} (ht : ∀ V, Tendsto (fun i => ℓ V (t i)) l atTop) :
    Tendsto (fun i => homComplexDeviation τ act ν da u P m B (t i)) l (𝓝 0) := by
  have h1 := hom_period_mean (da := da) (τ := τ) hi (hom_complex_limit hr hj) hb hu hN' hN
    (C := C + ‖m‖) (fun z g => by
      rw [abs_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (add_le_add_right (hC z g) _)) hB ht
  simpa only [hom_complex_deviation_norm] using h1

/-- Corollary 14.6 for measurable complex periods, from two applications of the real theorem
`hom_period_mean`, to Re P and to Im P, with the same box and weights. The box must be measurable. -/
theorem hom_complex_mean_parts [Finite S] [Countable O] [ProperSpace Z] [SecondCountableTopology W]
    (hi : HomPeriodInputs ν u act chr I iso h ℓ c)
    (hr : HomPeriodLimit act chr iso h (fun z y a => (P z y a).re) m.re)
    (hj : HomPeriodLimit act chr iso h (fun z y a => (P z y a).im) m.im)
    (hb : VolumeBoxBound ν u) (hu : Measurable u) {N : ℝ≥0∞} (hN' : N ≠ ⊤)
    (hN : ∀ y, ∑' z, (range (act z)).indicator (fun _ => ENNReal.ofReal (τ z)) y ≤ N)
    (hP : ∀ z, Measurable (Function.uncurry (P z)))
    {C : ℝ} (hC : ∀ z g, ‖P z (act z g) (chr z g)‖ ≤ C) (hB : Bornology.IsBounded B)
    (hB' : MeasurableSet B) {l : Filter ι} {t : ι → W × Z}
    (ht : ∀ V, Tendsto (fun i => ℓ V (t i)) l atTop) :
    Tendsto (fun i => homComplexDeviation τ act ν da u P m B (t i)) l (𝓝 0) :=
  (hom_complex_deviation_iff hu hB' hP).mpr
    ⟨hom_period_mean hi hr hb hu hN' hN
      (fun z g => (Complex.abs_re_le_norm _).trans (hC z g)) hB ht,
    hom_period_mean hi hj hb hu hN' hN
      (fun z g => (Complex.abs_im_le_norm _).trans (hC z g)) hB ht⟩

/-! ### The tested sum -/

omit [NormedSpace ℝ W] [NormedSpace ℝ Z] in
/-- A tested orbit sum splits into the sums with the real and imaginary parts of the period. Both of
these sums converge absolutely, because the test is supported in one box. -/
theorem hom_complex_split [Countable O] [ProperSpace Z]
    (hΩ : ∀ z, MeasurableSet (range (act z))) (hτ : ∀ z, 0 ≤ τ z) (hb : VolumeBoxBound ν u)
    (hu : Measurable u) {N : ℝ≥0∞} (hN' : N ≠ ⊤)
    (hN : ∀ y, ∑' z, (range (act z)).indicator (fun _ => ENNReal.ofReal (τ z)) y ≤ N)
    (hP : ∀ z, Measurable (Function.uncurry (P z))) {C : ℝ}
    (hC : ∀ z, ∀ y ∈ range (act z), ∀ a, ‖P z y a‖ ≤ C) {θ : Y → Z → ℂ} {T : W × Z} {r K : ℝ}
    (hθ : Measurable (Function.uncurry θ)) (hK : ∀ y a, ‖θ y a‖ ≤ K)
    (hz : ∀ y a, r < ‖(u y, a) - T‖ → θ y a = 0) :
    Summable (fun z => (τ z : ℂ) *
        ∫ y in range (act z), ∫ a, θ y a * ((P z y a).re : ℂ) ∂da ∂ν) ∧
      Summable (fun z => (τ z : ℂ) *
        ∫ y in range (act z), ∫ a, θ y a * ((P z y a).im : ℂ) ∂da ∂ν) ∧
      ∑' z, (τ z : ℂ) * ∫ y in range (act z), ∫ a, θ y a * P z y a ∂da ∂ν =
        ∑' z, (τ z : ℂ) * ∫ y in range (act z), ∫ a, θ y a * ((P z y a).re : ℂ) ∂da ∂ν +
          (∑' z, (τ z : ℂ) * ∫ y in range (act z), ∫ a, θ y a * ((P z y a).im : ℂ) ∂da ∂ν) *
            Complex.I := by
  obtain ⟨M, hM, hvol⟩ := hb r
  have hbi := ne_top_of_le_ne_top hM (hvol T.1)
  obtain ⟨L, hL⟩ := hom_orbit_box_bound (da := da) hΩ hτ hb hu hN' hN r (K * C)
  have hmr (z : O) : Measurable (Function.uncurry fun y a => θ y a * ((P z y a).re : ℂ)) :=
    hθ.mul (Complex.measurable_ofReal.comp (Complex.measurable_re.comp (hP z)))
  have hmi (z : O) : Measurable (Function.uncurry fun y a => θ y a * ((P z y a).im : ℂ)) :=
    hθ.mul (Complex.measurable_ofReal.comp (Complex.measurable_im.comp (hP z)))
  have hkr (z : O) (y : Y) (hy : y ∈ range (act z)) (a : Z) :
      ‖θ y a * ((P z y a).re : ℂ)‖ ≤ K * C := by
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (hK y a) ((Complex.abs_re_le_norm _).trans (hC z y hy a)) (norm_nonneg _)
      ((norm_nonneg _).trans (hK y a))
  have hki (z : O) (y : Y) (hy : y ∈ range (act z)) (a : Z) :
      ‖θ y a * ((P z y a).im : ℂ)‖ ≤ K * C := by
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (hK y a) ((Complex.abs_im_le_norm _).trans (hC z y hy a)) (norm_nonneg _)
      ((norm_nonneg _).trans (hK y a))
  have h0r (z : O) (y : Y) (a : Z) (ha : r < ‖(u y, a) - T‖) :
      θ y a * ((P z y a).re : ℂ) = 0 := by rw [hz y a ha, zero_mul]
  have h0i (z : O) (y : Y) (a : Z) (ha : r < ‖(u y, a) - T‖) :
      θ y a * ((P z y a).im : ℂ) = 0 := by rw [hz y a ha, zero_mul]
  have hs1 := (hL T _ hkr h0r).1
  have hs2 := (hL T _ hki h0i).1
  refine ⟨hs1, hs2, ?_⟩
  rw [← tsum_mul_right, ← hs1.tsum_add (hs2.mul_right _)]
  congr 1
  funext z
  obtain ⟨a1, o1⟩ := hom_box_integrable (da := da) (ν := ν) (hmr z) hu hbi (hkr z) (h0r z)
  obtain ⟨a2, o2⟩ := hom_box_integrable (da := da) (ν := ν) (hmi z) hu hbi (hki z) (h0i z)
  rw [mul_assoc, ← mul_add, ← integral_mul_const, ← integral_add o1 (o2.mul_const _)]
  congr 1
  refine setIntegral_congr_fun (hΩ z) fun y hy => ?_
  beta_reduce
  rw [← integral_mul_const, ← integral_add (a1 y hy) ((a2 y hy).mul_const _)]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  beta_reduce
  conv_lhs => rw [← Complex.re_add_im (P z y a)]
  ring

/-- Replacement of complex periods by their mean in a tested orbit sum, by two applications of the
real theorem `hom_period_replace` with the same tests and boxes. -/
theorem hom_complex_replace [Finite S] [Countable O] [ProperSpace Z]
    (hi : HomPeriodInputs ν u act chr I iso h ℓ c)
    (hr : HomPeriodLimit act chr iso h (fun z y a => (P z y a).re) m.re)
    (hj : HomPeriodLimit act chr iso h (fun z y a => (P z y a).im) m.im)
    (hb : VolumeBoxBound ν u) (hu : Measurable u) (hτ : ∀ z, 0 ≤ τ z) {N : ℝ≥0∞} (hN' : N ≠ ⊤)
    (hN : ∀ y, ∑' z, (range (act z)).indicator (fun _ => ENNReal.ofReal (τ z)) y ≤ N)
    (hP : ∀ z, Measurable (Function.uncurry (P z)))
    {C : ℝ} (hC : ∀ z g, ‖P z (act z g) (chr z g)‖ ≤ C) {l : Filter ι} {t : ι → W × Z}
    (ht : ∀ V, Tendsto (fun i => ℓ V (t i)) l atTop) {θ : ι → Y → Z → ℂ} {r K : ℝ}
    (hθ : ∀ i, Measurable (Function.uncurry (θ i))) (hK : ∀ i y a, ‖θ i y a‖ ≤ K)
    (hz : ∀ i y a, r < ‖(u y, a) - t i‖ → θ i y a = 0) :
    Tendsto (fun i => ∑' z, (τ z : ℂ) * ∫ y in range (act z), ∫ a, θ i y a * P z y a ∂da ∂ν -
      m * ∑' z, (τ z : ℂ) * ∫ y in range (act z), ∫ a, θ i y a ∂da ∂ν) l (𝓝 0) := by
  have h1 := hom_period_replace (da := da) hi hr hb hu hτ hN' hN
    (fun z => Complex.measurable_re.comp (hP z))
    (fun z g => (Complex.abs_re_le_norm _).trans (hC z g)) ht hθ hK hz
  have h2 := hom_period_replace (da := da) hi hj hb hu hτ hN' hN
    (fun z => Complex.measurable_im.comp (hP z))
    (fun z g => (Complex.abs_im_le_norm _).trans (hC z g)) ht hθ hK hz
  have h3 := h1.add (h2.mul_const Complex.I)
  rw [zero_mul, add_zero] at h3
  refine h3.congr fun i => ?_
  rw [(hom_complex_split hi.orbit hτ hb hu hN' hN hP (fun z y hy a => by
    obtain ⟨g, rfl, rfl⟩ := hi.lift z y hy a
    exact hC z g) (hθ i) (hK i) (hz i)).2.2]
  conv_rhs => rw [← Complex.re_add_im m]
  ring

end Mean

/-! ### The sum (15.1) -/

section Adelic

variable {A E BU BX : Type*} {PP : Type*} [Fintype BU] [AddCommGroup BU] [Fintype BX]
    [AddCommGroup BX] [MeasurableSpace A] [TopologicalSpace A] [CompactSpace A]
    [OpensMeasurableSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace (E →L[ℝ] ℝ)] [MeasurableSpace Y] [MeasurableSpace Z]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [BorelSpace Z] {r : ℕ}
    {D : CountingData PP A (E →L[ℝ] ℝ)} {C : Set E} {dt : Measure (E →L[ℝ] ℝ)}
    {ω : Measure A} {evU : BU → Y → ℂ} {evX : BX → A → ℂ} {j : BX →+ BU}
    (H : AdelicData D C dt ω evX Y Z r)

/-- The right side of (15.1) for complex periods. -/
noncomputable def homComplexSum (τ : O → ℝ) (act : O → G → Y) (P : O → Y → Z → ℂ) (φ : A → ℂ)
    (g : (E →L[ℝ] ℝ) → ℝ) (t : E →L[ℝ] ℝ) : ℂ :=
  ∑' z, (τ z : ℂ) * ∫ y in range (act z), ∫ a,
    φ (H.ξ y) * (g (H.chart.symm ((H.u y, a) - H.chart t)) : ℂ) * P z y a ∂H.da ∂H.ν

omit [CompactSpace A] [OpensMeasurableSpace A] [BorelSpace Z] in
/-- For real periods this is the sum `homPeriodSum` of the real theory. -/
theorem hom_complex_sum_ofReal (τ : O → ℝ) (act : O → G → Y) (P : O → Y → Z → ℝ) (φ : A → ℂ)
    (g : (E →L[ℝ] ℝ) → ℝ) (t : E →L[ℝ] ℝ) :
    homComplexSum H τ act (fun z y a => (P z y a : ℂ)) φ g t = homPeriodSum H τ act P φ g t := rfl

variable {act : O → G → Y} {chr : O → G → Z} {I : Pl → Set Y} {iso : Pl → O → Prop}
    {h : S → O → G → ℝ} {L : S → E} {c : S → Y → ℝ} {P : O → Y → Z → ℂ} {m : ℂ} {τ : O → ℝ}
    {φ : A → ℂ} {g : (E →L[ℝ] ℝ) → ℝ}

/-- Absolute convergence of (15.1) for bounded measurable complex periods, with a bound independent
of t. -/
theorem hom_complex_sum_bounded [Countable O] [FiniteDimensional ℝ Z]
    (hi : HomPeriodInputs H.ν H.u act chr I iso h (fun V => homClassPairing H (L V)) c)
    (hb : HomBrauerBridge evU evX H.ξ j) (hτ : ∀ z, 0 ≤ τ z)
    (horb : ∀ y, HasSum (fun z => (range (act z)).indicator (fun _ => (τ z : ℂ)) y)
      (∑ b, evU b y))
    (hP : ∀ z, Measurable (Function.uncurry (P z)))
    {M : ℝ} (hM : ∀ z g, ‖P z (act z g) (chr z g)‖ ≤ M)
    (hφ : Continuous φ) (hg : Continuous g) (hc : HasCompactSupport g) :
    ∃ N : ℝ, ∀ t, (∀ z, (∀ y ∈ range (act z), Integrable (fun a =>
          φ (H.ξ y) * (g (H.chart.symm ((H.u y, a) - H.chart t)) : ℂ) * P z y a) H.da) ∧
        IntegrableOn (fun y => ∫ a,
          φ (H.ξ y) * (g (H.chart.symm ((H.u y, a) - H.chart t)) : ℂ) * P z y a ∂H.da)
          (range (act z)) H.ν) ∧
      Summable (fun z => (τ z : ℂ) * ∫ y in range (act z), ∫ a,
        φ (H.ξ y) * (g (H.chart.symm ((H.u y, a) - H.chart t)) : ℂ) * P z y a ∂H.da ∂H.ν) ∧
      ‖homComplexSum H τ act P φ g t‖ ≤ N := by
  letI := H.haar_da
  haveI : ProperSpace Z := FiniteDimensional.proper_real Z
  obtain ⟨R, K, hK, hz⟩ := hom_test_box H.chart H.ξ H.u hφ hg hc
  obtain ⟨N, hN⟩ := hom_orbit_box_bound (da := H.da) hi.orbit hτ H.bounded H.measurable_u
    (ENNReal.natCast_ne_top _) (hom_orbit_multiplicity hb hτ horb) R (K * M)
  have hle (t : E →L[ℝ] ℝ) (z : O) (y : Y) (hy : y ∈ range (act z)) (a : Z) :
      ‖φ (H.ξ y) * (g (H.chart.symm ((H.u y, a) - H.chart t)) : ℂ) * P z y a‖ ≤ K * M := by
    obtain ⟨k, rfl, rfl⟩ := hi.lift z y hy a
    rw [norm_mul]
    exact mul_le_mul (hK _ _ _) (hM z k) (norm_nonneg _)
      ((norm_nonneg _).trans (hK (H.chart t) (act z k) (chr z k)))
  have h0 (t : E →L[ℝ] ℝ) (z : O) (y : Y) (a : Z) (ha : R < ‖(H.u y, a) - H.chart t‖) :
      φ (H.ξ y) * (g (H.chart.symm ((H.u y, a) - H.chart t)) : ℂ) * P z y a = 0 := by
    rw [hz _ y a ha, zero_mul]
  refine ⟨N, fun t => ⟨fun z => ?_, hN (H.chart t) _ (hle t) (h0 t)⟩⟩
  obtain ⟨M', hM', hvol⟩ := H.bounded R
  exact hom_box_integrable (da := H.da) ((hom_test_measurable H hφ hg (H.chart t)).mul (hP z))
    H.measurable_u (ne_top_of_le_ne_top hM' (hvol (H.chart t).1)) (hle t z) (h0 t z)

/-- Replacement of complex periods by their mean in (15.1), as ⟨L, t⟩ → ∞ for every nonzero L in the
effective cone. -/
theorem hom_complex_sum_replace [Finite S] [Countable O] [FiniteDimensional ℝ Z]
    (hi : HomPeriodInputs H.ν H.u act chr I iso h (fun V => homClassPairing H (L V)) c)
    (hL : ∀ V, L V ∈ C ∧ L V ≠ 0)
    (hr : HomPeriodLimit act chr iso h (fun z y a => (P z y a).re) m.re)
    (hj : HomPeriodLimit act chr iso h (fun z y a => (P z y a).im) m.im)
    (hb : HomBrauerBridge evU evX H.ξ j) (hτ : ∀ z, 0 ≤ τ z)
    (horb : ∀ y, HasSum (fun z => (range (act z)).indicator (fun _ => (τ z : ℂ)) y)
      (∑ b, evU b y))
    (hP : ∀ z, Measurable (Function.uncurry (P z)))
    {M : ℝ} (hM : ∀ z g, ‖P z (act z g) (chr z g)‖ ≤ M)
    (hφ : Continuous φ) (hg : Continuous g) (hc : HasCompactSupport g) :
    Tendsto (fun t => homComplexSum H τ act P φ g t -
      m * homOrbitSum H τ (fun z => range (act z)) φ g t) (deepFilter C) (𝓝 0) := by
  letI := H.haar_da
  haveI : ProperSpace Z := FiniteDimensional.proper_real Z
  obtain ⟨R, K, hK, hz⟩ := hom_test_box H.chart H.ξ H.u hφ hg hc
  have ht (V : S) : Tendsto (fun t => homClassPairing H (L V) (H.chart t)) (deepFilter C) atTop := by
    simp only [hom_class_pairing]
    exact tendsto_deepFilter_iff.mp tendsto_id (L V) (hL V).1 (hL V).2
  have hs := hom_complex_replace (da := H.da) hi hr hj H.bounded H.measurable_u hτ
    (ENNReal.natCast_ne_top _) (hom_orbit_multiplicity hb hτ horb) hP hM ht
    (fun t => hom_test_measurable H hφ hg (H.chart t)) (fun t => hK (H.chart t))
    (fun t => hz (H.chart t))
  refine hs.congr fun t => ?_
  rw [← hom_period_sum_one H φ g t]
  simp only [homComplexSum, homPeriodSum, Complex.ofReal_one, mul_one]

end Adelic

/-! ### Periods on the quotient -/

/-- The data defining 𝒫_z(Ψ; y, a) for all rational orbits at once. `X` is [G] and `p` the projection
from G(𝔸). At z, `H z` is G_z(𝔸) with inclusion `ι z`, `L z` is Log_z, `Q z` is [G_z]¹ with projection
`q z` and section `s z`, `T z k` is right translation by k, and `π z` is the normalized measure. No field
mentions a test function, a limit or a mean. -/
structure HomPeriodModel [Group G] [MeasurableSpace G] [AddCommGroup Z] {X : Type*}
    (act : O → G → Y) (chr : O → G → Z) (p : G → X) (H Q : O → Type*) [∀ z, Group (H z)]
    [∀ z, MeasurableSpace (Q z)] where
  ι : ∀ z, H z →* G
  L : ∀ z, H z →* Multiplicative Z
  q : ∀ z, (L z).ker → Q z
  s : ∀ z, Q z → (L z).ker
  T : ∀ z, (L z).ker → Q z ≃ᵐ Q z
  π : ∀ z, Measure (Q z)
  /-- The fibers of g ↦ z·g are the cosets of the stabilizer. -/
  fiber : ∀ z g g', act z g' = act z g ↔ ∃ k, ι z k * g = g'
  /-- The shift of the character coordinates. -/
  shift : ∀ z k g, chr z (ι z k * g) = chr z g - (L z k).toAdd
  right_inverse : ∀ z, Function.RightInverse (s z) (q z)
  translate : ∀ z k k', T z k' (q z k) = q z (k * k')
  probability : ∀ z, IsProbabilityMeasure (π z)
  invariant : ∀ z k, MeasurePreserving (T z k) (π z) (π z)
  measurable_section : ∀ z, Measurable fun x => ι z (s z x).val
  /-- Left translation by rational points of the stabilizer does not change the class in [G]. -/
  descend : ∀ z k k', q z k = q z k' → ∀ g, p (ι z k.val * g) = p (ι z k'.val * g)

section Model

variable [Group G] [MeasurableSpace G] {X : Type*} {H Q : O → Type*} [∀ z, Group (H z)]
    [∀ z, MeasurableSpace (Q z)] {p : G → X} {act : O → G → Y} {chr : O → G → Z}

section Period

variable [AddCommGroup Z] (D : HomPeriodModel act chr p H Q) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]

open Classical in
/-- The period 𝒫_z(Ψ; y, a) of (13.3), for Ψ with values in E. It is zero if (y, a) has no lift.
It is meant for complete E; the Bochner integral is zero otherwise. -/
noncomputable def HomPeriodModel.period (Ψ : X → E) (z : O) (y : Y) (a : Z) : E :=
  if hg : ∃ g, act z g = y ∧ chr z g = a then
    ∫ x, Ψ (p (D.ι z (D.s z x).val * hg.choose)) ∂D.π z else 0

/-- The period is the integral at every lift g. -/
theorem hom_model_period (Ψ : X → E) (z : O) (g : G) :
    D.period Ψ z (act z g) (chr z g) = ∫ x, Ψ (p (D.ι z (D.s z x).val * g)) ∂D.π z := by
  have hg : ∃ g', act z g' = act z g ∧ chr z g' = chr z g := ⟨g, rfl, rfl⟩
  rw [HomPeriodModel.period, dif_pos hg]
  obtain ⟨k, hk⟩ := (hom_fiber_iff (D.ι z) (D.L z) (D.fiber z) (D.shift z) g hg.choose).mp
    hg.choose_spec
  have ht : (fun x => Ψ (p (D.ι z (D.s z x).val * hg.choose))) =
      (fun x => Ψ (p (D.ι z (D.s z x).val * g))) ∘ D.T z k :=
    hom_period_translate (D.ι z) (D.L z) (Ψ := Ψ ∘ p) (D.right_inverse z) (D.right_inverse z)
      (fun h k => D.translate z h k) (fun h h' he g => congrArg Ψ (D.descend z h h' he g)) k hk
  rw [ht]
  exact (D.invariant z k).integral_comp' fun x => Ψ (p (D.ι z (D.s z x).val * g))

/-- For real Ψ this is the period `homPeriod` of §13. -/
theorem hom_model_period_real (Ψ : X → ℝ) (z : O) (g : G) :
    D.period Ψ z (act z g) (chr z g) = homPeriod (D.ι z) (D.L z) (D.π z) (D.s z) (Ψ ∘ p) g :=
  hom_model_period D Ψ z g

/-- A bound for Ψ bounds the periods at every (y, a) with a lift. -/
theorem hom_model_bound {Ψ : X → E} {C : ℝ} (hC : ∀ x, ‖Ψ x‖ ≤ C) (z : O) (y : Y) (a : Z)
    (hy : ∃ g, act z g = y ∧ chr z g = a) : ‖D.period Ψ z y a‖ ≤ C := by
  obtain ⟨g, rfl, rfl⟩ := hy
  haveI := D.probability z
  rw [hom_model_period]
  simpa [measureReal_def] using
    norm_integral_le_of_norm_le_const (μ := D.π z) (Eventually.of_forall fun x => hC (p _))

variable [MeasurableSpace X] [MeasurableMul₂ G]

omit [NormedSpace ℝ E] in
/-- Bounded measurable tests are integrable along every coset. -/
theorem hom_model_integrable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hp : Measurable p) {Ψ : X → E} (hΨ : Measurable Ψ) {C : ℝ} (hC : ∀ x, ‖Ψ x‖ ≤ C) (z : O)
    (g : G) : Integrable (fun x => Ψ (p (D.ι z (D.s z x).val * g))) (D.π z) := by
  haveI := D.probability z
  exact (integrable_const C).mono'
    (hΨ.comp (hp.comp ((D.measurable_section z).mul_const g))).aestronglyMeasurable
    (Eventually.of_forall fun _ => hC _)

/-- The real and imaginary parts of the period of Ψ are the periods of the parts of Ψ. -/
theorem hom_model_parts (hp : Measurable p) {Ψ : X → ℂ} (hΨ : Measurable Ψ) {C : ℝ}
    (hC : ∀ x, ‖Ψ x‖ ≤ C) (z : O) (y : Y) (a : Z) :
    (D.period Ψ z y a).re = D.period (fun x => (Ψ x).re) z y a ∧
      (D.period Ψ z y a).im = D.period (fun x => (Ψ x).im) z y a := by
  by_cases hg : ∃ g, act z g = y ∧ chr z g = a
  · obtain ⟨g, rfl, rfl⟩ := hg
    have hi := hom_model_integrable D hp hΨ hC z g
    simp only [hom_model_period]
    exact ⟨(Complex.reCLM.integral_comp_comm hi).symm, (Complex.imCLM.integral_comp_comm hi).symm⟩
  · simp [HomPeriodModel.period, dif_neg hg]

end Period

/-- Measurable lifts: on each Ω_z there is a measurable choice of g with z·g = y and a_z(g) = a. The
manuscript takes local sections in the proof of Proposition 13.1. -/
def HomMeasurableLift [MeasurableSpace Y] [MeasurableSpace Z] (act : O → G → Y)
    (chr : O → G → Z) : Prop :=
  ∀ z, ∃ σ : Y × Z → G, Measurable σ ∧
    ∀ y ∈ range (act z), ∀ a, act z (σ (y, a)) = y ∧ chr z (σ (y, a)) = a

/-- With measurable lifts the periods are jointly measurable in (y, a). This proves the hypothesis
`hP` of the real and complex replacement theorems. -/
theorem hom_model_measurable [AddCommGroup Z] (D : HomPeriodModel act chr p H Q)
    [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace X] [MeasurableMul₂ G] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (hΩ : ∀ z, MeasurableSet (range (act z)))
    (hσ : HomMeasurableLift act chr) (hp : Measurable p) {Ψ : X → E} (hΨ : Measurable Ψ) (z : O) :
    Measurable (Function.uncurry (D.period Ψ z)) := by
  classical
  haveI := D.probability z
  obtain ⟨σ, hm, hl⟩ := hσ z
  have h1 : Measurable fun w : (Y × Z) × Q z => Ψ (p (D.ι z (D.s z w.2).val * σ w.1)) :=
    hΨ.comp (hp.comp (((D.measurable_section z).comp measurable_snd).mul (hm.comp measurable_fst)))
  have h2 := (h1.stronglyMeasurable.integral_prod_right' (ν := D.π z)).measurable
  have he : Function.uncurry (D.period Ψ z) = (Prod.fst ⁻¹' range (act z)).indicator
      fun w : Y × Z => ∫ x, Ψ (p (D.ι z (D.s z x).val * σ w)) ∂D.π z := by
    funext ⟨y, a⟩
    by_cases hy : y ∈ range (act z)
    · rw [indicator_of_mem (by exact hy), Function.uncurry_apply_pair]
      obtain ⟨h3, h4⟩ := hl y hy a
      have h5 := hom_model_period D Ψ z (σ (y, a))
      rw [h3, h4] at h5
      exact h5
    · rw [indicator_of_not_mem (by exact hy), Function.uncurry_apply_pair, HomPeriodModel.period,
        dif_neg]
      rintro ⟨g, rfl, -⟩
      exact hy ⟨g, rfl⟩
  rw [he]
  exact h2.indicator (measurable_fst (hΩ z))

/-- Theorem 14.4 for every real test function in C_c([G]), with the mean over [G] as the limit. The
place, the orbits and the translations are quantified inside `HomPeriodLimit`, for each test. -/
def HomRealEquidistribution [AddCommGroup Z] (D : HomPeriodModel act chr p H Q)
    [TopologicalSpace X] [MeasurableSpace X] (dx : Measure X) (iso : Pl → O → Prop)
    (h : S → O → G → ℝ) : Prop :=
  ∀ ψ : X → ℝ, Continuous ψ → HasCompactSupport ψ →
    HomPeriodLimit act chr iso h (D.period ψ) (∫ x, ψ x ∂dx)

section Tests

variable [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableMul₂ G]
    {dx : Measure X} {iso : Pl → O → Prop} {h : S → O → G → ℝ}

/-- Theorem 14.4 for the two parts of a complex test function, with the two parts of its mean. -/
theorem hom_model_limits [AddCommGroup Z] (D : HomPeriodModel act chr p H Q)
    [IsFiniteMeasureOnCompacts dx] (hp : Measurable p) (hl : HomRealEquidistribution D dx iso h)
    {Ψ : X → ℂ} (hΨ : Continuous Ψ) (hc : HasCompactSupport Ψ) :
    HomPeriodLimit act chr iso h (fun z y a => (D.period Ψ z y a).re) (∫ x, Ψ x ∂dx).re ∧
      HomPeriodLimit act chr iso h (fun z y a => (D.period Ψ z y a).im) (∫ x, Ψ x ∂dx).im := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hΨ
  have hi := hΨ.integrable_of_hasCompactSupport (μ := dx) hc
  have h1 := hl _ (Complex.continuous_re.comp hΨ) (hc.comp_left Complex.zero_re)
  have h2 := hl _ (Complex.continuous_im.comp hΨ) (hc.comp_left Complex.zero_im)
  have e1 : ∫ x, (Ψ x).re ∂dx = (∫ x, Ψ x ∂dx).re := Complex.reCLM.integral_comp_comm hi
  have e2 : ∫ x, (Ψ x).im ∂dx = (∫ x, Ψ x ∂dx).im := Complex.imCLM.integral_comp_comm hi
  simp only [Function.comp_def, e1] at h1
  simp only [Function.comp_def, e2] at h2
  constructor
  · simpa only [(hom_model_parts D hp hΨ.measurable hC _ _ _).1] using h1
  · simpa only [(hom_model_parts D hp hΨ.measurable hC _ _ _).2] using h2

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Y] [MeasurableSpace Z]
    [BorelSpace Z] (D : HomPeriodModel act chr p H Q)

/-- Corollary 14.6 for every complex Ψ ∈ C_c([G]), reduced to Theorem 14.4 for real test functions,
the geometric inputs `hi`, the volume bound (3.1) and the multiplicity bound. The periods are the
quotient integrals of Ψ and the mean is the integral of Ψ over [G]. -/
theorem hom_model_mean [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W]
    {ν : Measure Y} {da : Measure Z} [da.IsAddHaarMeasure] {u : Y → W} {I : Pl → Set Y}
    {ℓ : S → (W × Z) →L[ℝ] ℝ} {c : S → Y → ℝ} {τ : O → ℝ} [Finite S] [Countable O] [ProperSpace Z]
    [IsFiniteMeasureOnCompacts dx] (hi : HomPeriodInputs ν u act chr I iso h ℓ c)
    (hp : Measurable p) (hl : HomRealEquidistribution D dx iso h) (hb : VolumeBoxBound ν u)
    (hu : Measurable u) {N : ℝ≥0∞} (hN' : N ≠ ⊤)
    (hN : ∀ y, ∑' z, (range (act z)).indicator (fun _ => ENNReal.ofReal (τ z)) y ≤ N)
    {Ψ : X → ℂ} (hΨ : Continuous Ψ) (hc : HasCompactSupport Ψ) {B : Set (W × Z)}
    (hB : Bornology.IsBounded B) {l : Filter ι} {t : ι → W × Z}
    (ht : ∀ V, Tendsto (fun i => ℓ V (t i)) l atTop) :
    Tendsto (fun i => homComplexDeviation τ act ν da u (D.period Ψ) (∫ x, Ψ x ∂dx) B (t i)) l
      (𝓝 0) := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hΨ
  obtain ⟨h1, h2⟩ := hom_model_limits D hp hl hΨ hc
  exact hom_complex_mean hi h1 h2 hb hu hN' hN
    (fun z g => hom_model_bound D hC z _ _ ⟨g, rfl, rfl⟩) hB ht

/-- The use of Corollary 14.6 in (15.1), for every complex Ψ ∈ C_c([G]), complex φ and real-valued
height test g. Measurability and boundedness of the periods are proved from measurable lifts and from Ψ. -/
theorem hom_model_sum_replace {A E BU BX PP : Type*} [Fintype BU] [AddCommGroup BU] [Fintype BX]
    [AddCommGroup BX] [MeasurableSpace A] [TopologicalSpace A] [CompactSpace A]
    [OpensMeasurableSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace (E →L[ℝ] ℝ)] {r : ℕ} {D₀ : CountingData PP A (E →L[ℝ] ℝ)} {C : Set E}
    {dt : Measure (E →L[ℝ] ℝ)} {ω : Measure A} {evU : BU → Y → ℂ} {evX : BX → A → ℂ}
    {j : BX →+ BU} (H₀ : AdelicData D₀ C dt ω evX Y Z r) {I : Pl → Set Y} {L : S → E}
    {c : S → Y → ℝ} {τ : O → ℝ} [Finite S] [Countable O] [FiniteDimensional ℝ Z]
    [IsFiniteMeasureOnCompacts dx]
    (hi : HomPeriodInputs H₀.ν H₀.u act chr I iso h (fun V => homClassPairing H₀ (L V)) c)
    (hL : ∀ V, L V ∈ C ∧ L V ≠ 0) (hp : Measurable p) (hσ : HomMeasurableLift act chr)
    (hl : HomRealEquidistribution D dx iso h) (hb : HomBrauerBridge evU evX H₀.ξ j)
    (hτ : ∀ z, 0 ≤ τ z)
    (horb : ∀ y, HasSum (fun z => (range (act z)).indicator (fun _ => (τ z : ℂ)) y)
      (∑ b, evU b y))
    {Ψ : X → ℂ} (hΨ : Continuous Ψ) (hc : HasCompactSupport Ψ) {φ : A → ℂ}
    {g : (E →L[ℝ] ℝ) → ℝ} (hφ : Continuous φ) (hg : Continuous g) (hg' : HasCompactSupport g) :
    Tendsto (fun t => homComplexSum H₀ τ act (D.period Ψ) φ g t -
      (∫ x, Ψ x ∂dx) * homOrbitSum H₀ τ (fun z => range (act z)) φ g t) (deepFilter C) (𝓝 0) := by
  obtain ⟨K, hK⟩ := hc.exists_bound_of_continuous hΨ
  obtain ⟨h1, h2⟩ := hom_model_limits D hp hl hΨ hc
  exact hom_complex_sum_replace H₀ hi hL h1 h2 hb hτ horb
    (hom_model_measurable D hi.orbit hσ hp hΨ.measurable)
    (fun z g => hom_model_bound D hK z _ _ ⟨g, rfl, rfl⟩) hφ hg hg'

end Tests

end Model

/-! ### An example

One orbit on the plane G = ℝ × ℝ, with z·g the first coordinate and a_z(g) the second. The
stabilizer is the second axis and its kernel quotient is a point. [G] is replaced by the one-point
compactification of the first axis, with the unit mass at infinity. Theorem 14.4 for real tests is
then continuity at infinity, and the periods Ψ(y) are not constant. -/

section Example

variable [MeasurableSpace (Multiplicative (ℝ × ℝ))]

/-- The quotient data of the example. -/
noncomputable def homExampleModel :
    HomPeriodModel (fun _ : Unit => fun g : Multiplicative (ℝ × ℝ) => g.toAdd.1)
      (fun _ g => g.toAdd.2) (fun g => (g.toAdd.1 : OnePoint ℝ)) (fun _ => Multiplicative ℝ)
      (fun _ => Unit) where
  ι _ := AddMonoidHom.toMultiplicative (AddMonoidHom.inr ℝ ℝ)
  L _ := AddMonoidHom.toMultiplicative (-AddMonoidHom.id ℝ)
  q _ _ := ()
  s _ _ := 1
  T _ _ := MeasurableEquiv.refl _
  π _ := Measure.dirac ()
  fiber _ g g' := by
    constructor
    · intro he
      refine ⟨Multiplicative.ofAdd (g'.toAdd.2 - g.toAdd.2), ?_⟩
      apply Multiplicative.toAdd.injective
      refine Prod.ext ?_ ?_
      · simpa using he.symm
      · simp
    · rintro ⟨k, rfl⟩
      simp
  shift _ k g := by simp [add_comm]
  right_inverse _ _ := rfl
  translate _ _ _ := rfl
  probability _ := inferInstance
  invariant _ _ := MeasurePreserving.id _
  measurable_section _ := measurable_const
  descend _ k k' _ g := by simp

/-- The period in the example is the value of Ψ at the orbit point. -/
theorem hom_model_example_period (Ψ : OnePoint ℝ → ℂ) (y a : ℝ) :
    homExampleModel.period Ψ () y a = Ψ y := by
  have h1 := hom_model_period homExampleModel Ψ () (Multiplicative.ofAdd (y, a))
  simpa [homExampleModel] using h1

/-- Theorem 14.4 for all real tests in the example: continuity at infinity. -/
theorem hom_model_example_limit [MeasurableSpace (OnePoint ℝ)] [BorelSpace (OnePoint ℝ)] :
    HomRealEquidistribution homExampleModel (Measure.dirac (OnePoint.infty : OnePoint ℝ))
      (fun (_ : Unit) _ => True) (fun _ : Unit => fun _ g => g.toAdd.1) := by
  intro ψ hψ _ v z g _ hg
  have h1 : Tendsto (fun i => ((g i).toAdd.1 : OnePoint ℝ)) atTop (𝓝 OnePoint.infty) := by
    refine (OnePoint.tendsto_coe_infty (X := ℝ)).comp ?_
    rw [coclosedCompact_eq_cocompact]
    exact (hg ()).mono_right atTop_le_cocompact
  have h2 := (hψ.tendsto OnePoint.infty).comp h1
  have h3 (i : ℕ) : homExampleModel.period ψ (z i) (g i).toAdd.1 (g i).toAdd.2 =
      ψ ((g i).toAdd.1 : OnePoint ℝ) := by
    have h4 := hom_model_period homExampleModel ψ (z i) (g i)
    simpa [homExampleModel] using h4
  rw [integral_dirac' _ _ hψ.stronglyMeasurable]
  simpa only [h3] using h2

/-- Corollary 14.6 in the example, for every continuous complex Ψ, with every hypothesis
discharged. -/
theorem hom_model_example_mean [BorelSpace (Multiplicative (ℝ × ℝ))]
    [MeasurableSpace (OnePoint ℝ)] [BorelSpace (OnePoint ℝ)] {Ψ : OnePoint ℝ → ℂ} (hΨ : Continuous Ψ) :
    Tendsto (fun x : ℝ => homComplexDeviation (fun _ : Unit => 1)
      (fun _ : Unit => fun g : Multiplicative (ℝ × ℝ) => g.toAdd.1) (volume : Measure ℝ)
      (volume : Measure ℝ) id (fun _ y _ => Ψ (y : OnePoint ℝ)) (Ψ OnePoint.infty)
      (Metric.closedBall 0 1) (x, (0 : ℝ))) atTop (𝓝 0) := by
  have hs : range (fun g : Multiplicative (ℝ × ℝ) => g.toAdd.1) = univ :=
    eq_univ_of_forall fun y => ⟨Multiplicative.ofAdd (y, 0), rfl⟩
  have hi : HomPeriodInputs (volume : Measure ℝ) (id : ℝ → ℝ)
      (fun _ : Unit => fun g : Multiplicative (ℝ × ℝ) => g.toAdd.1) (fun _ g => g.toAdd.2)
      (fun _ : Unit => univ) (fun _ _ => True) (fun _ : Unit => fun _ g => g.toAdd.1)
      (fun _ => ContinuousLinearMap.fst ℝ ℝ ℝ) (fun _ _ => 0) :=
    { orbit := fun _ => by rw [hs]; exact MeasurableSet.univ
      lift := fun _ y _ a => ⟨Multiplicative.ofAdd (y, a), rfl, rfl⟩
      lang := fun _ _ _ _ _ => trivial
      comparison := ⟨0, fun _ _ _ => by simp⟩
      tight := fun _ _ _ => ⟨0, fun t => by simp⟩
      exhaust := fun _ _ _ => ⟨(), fun t => by simp⟩ }
  have hp : Measurable fun g : Multiplicative (ℝ × ℝ) => (g.toAdd.1 : OnePoint ℝ) :=
    (OnePoint.continuous_coe.comp (continuous_fst.comp continuous_toAdd)).measurable
  haveI : SecondCountableTopology (Multiplicative (ℝ × ℝ)) :=
    inferInstanceAs (SecondCountableTopology (ℝ × ℝ))
  have h1 := hom_model_mean (τ := fun _ : Unit => (1 : ℝ)) (da := volume) (N := 1)
    (B := Metric.closedBall 0 1) (t := fun x : ℝ => (x, (0 : ℝ))) homExampleModel hi hp
    hom_model_example_limit (fun r => ⟨ENNReal.ofReal (2 * r), ENNReal.ofReal_ne_top, fun t => by simp⟩)
    measurable_id ENNReal.one_ne_top (fun y => by simp [hs]) hΨ
    (HasCompactSupport.of_compactSpace Ψ) Metric.isBounded_closedBall fun _ => by
      simpa using tendsto_id
  have he : homExampleModel.period Ψ = fun _ (y : ℝ) (_ : ℝ) => Ψ y := by
    funext _ y a
    exact hom_model_example_period Ψ y a
  rw [integral_dirac' _ _ hΨ.stronglyMeasurable, he] at h1
  exact h1

end Example

end Manin
