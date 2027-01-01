import Manin.HomComparisonComplexHeight
import Manin.FormulaFour
import Manin.FromComparison

/-! The limit (4.5) of the comparison mean for a complex height test ψ, and the removal of the bump.

`meanLimit_of_adelicData` is (4.5) for real height tests. The comparison mean for complex ψ is the
combination of the means for Re ψ and Im ψ (`hom_height_mean_split`), and so is the target
β ∫ φ dω ∫ ψ dt. This gives (4.5) for complex ψ, with no limit of the mean as a hypothesis. The
volume limit of Proposition 3.1 for real tests, and the bound (3.1), are fields of `AdelicData`.

The translated limit (4.1) without a bump, for the metric of the family, follows for complex ψ from
the real theorem `translatedAlong_of_family`. Its hypotheses are the real estimate (4.7), or the
inputs of `hom_period_comparison`, and a `SmoothingFamily`. That structure contains condition (1) of
Proposition 4.3. The change to another continuous metric is not treated here. Proposition 15.1 and
the translated limit are not proved unconditionally. -/

namespace Manin

open Filter MeasureTheory Set Topology

/-! ### Complex height tests and the target of (4.5) -/

section Target

variable {P A V ι : Type*} [MeasurableSpace A] [NormedAddCommGroup V] [MeasurableSpace V]

/-- The height tests of the manuscript: continuous complex functions of compact support. -/
structure ComplexHeightTest (ψ : V → ℂ) : Prop where
  continuous : Continuous ψ
  compact : HasCompactSupport ψ

omit [MeasurableSpace V] in
/-- The real part is a real height test. -/
theorem complex_height_test_re {ψ : V → ℂ} (h : ComplexHeightTest ψ) :
    Continuous (fun x => (ψ x).re) ∧ HasCompactSupport fun x => (ψ x).re :=
  ⟨Complex.continuous_re.comp h.continuous, h.compact.comp_left (g := Complex.re) Complex.zero_re⟩

omit [MeasurableSpace V] in
/-- The imaginary part is a real height test. -/
theorem complex_height_test_im {ψ : V → ℂ} (h : ComplexHeightTest ψ) :
    Continuous (fun x => (ψ x).im) ∧ HasCompactSupport fun x => (ψ x).im :=
  ⟨Complex.continuous_im.comp h.continuous, h.compact.comp_left (g := Complex.im) Complex.zero_im⟩

omit [MeasurableSpace V] in
/-- Real height tests are complex height tests. -/
theorem complex_height_test_ofReal {g : V → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    ComplexHeightTest fun x => (g x : ℂ) :=
  ⟨Complex.continuous_ofReal.comp hg,
    hc.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero⟩

/-- The right side of (4.5): β ∫ φ dω ∫ ψ dt. Here ω is the measure `D.omega`, which `AdelicData`
identifies with the restriction to the Brauer set, and ∫ ψ dt is the complex integral. -/
noncomputable def complexMeanTarget (D : CountingData P A V) (dt : Measure V) (φ : A → ℂ)
    (ψ : V → ℂ) : ℂ :=
  (D.beta : ℂ) * (∫ a, φ a ∂D.omega) * ∫ w, ψ w ∂dt

omit [NormedAddCommGroup V] in
/-- For a real height test this is the limit in `MeanLimit`. -/
theorem complex_target_ofReal (D : CountingData P A V) (dt : Measure V) (φ : A → ℂ) (g : V → ℝ) :
    complexMeanTarget D dt φ (fun x => (g x : ℂ)) =
      (D.beta : ℂ) * (∫ a, φ a ∂D.omega) * ((∫ w, g w ∂dt : ℝ) : ℂ) := by
  rw [complexMeanTarget, integral_complex_ofReal]

/-- The target splits. -/
theorem complex_target_split [BorelSpace V] (D : CountingData P A V) (dt : Measure V)
    [IsFiniteMeasureOnCompacts dt] (φ : A → ℂ) {ψ : V → ℂ} (hψ : ComplexHeightTest ψ) :
    complexMeanTarget D dt φ ψ =
      (D.beta : ℂ) * (∫ a, φ a ∂D.omega) * ((∫ w, (ψ w).re ∂dt : ℝ) : ℂ) +
        (D.beta : ℂ) * (∫ a, φ a ∂D.omega) * ((∫ w, (ψ w).im ∂dt : ℝ) : ℂ) * Complex.I := by
  rw [complexMeanTarget,
    ← integral_parts (hψ.continuous.integrable_of_hasCompactSupport hψ.compact)]
  ring

variable [TopologicalSpace A]

/-- The limit (4.5) for complex height tests along a filter of translates. -/
def ComplexMeanLimit (D : CountingData P A V) (dt : Measure V) (l : Filter ι) (t : ι → V)
    (mean : (A → ℂ) → (V → ℂ) → V → ℂ) : Prop :=
  ∀ (φ : A → ℂ) (ψ : V → ℂ), Continuous φ → ComplexHeightTest ψ →
    Tendsto (fun i => mean φ ψ (t i)) l (𝓝 (complexMeanTarget D dt φ ψ))

variable {D : CountingData P A V} {dt : Measure V} {l : Filter ι} {t : ι → V}

/-- The complex limit contains the real one. -/
theorem meanLimit_of_complex {mean : (A → ℂ) → (V → ℂ) → V → ℂ}
    (hm : ComplexMeanLimit D dt l t mean) :
    MeanLimit D dt l t fun φ g => mean φ fun x => (g x : ℂ) := by
  intro φ g hφ hg hc
  rw [← complex_target_ofReal]
  exact hm φ _ hφ (complex_height_test_ofReal hg hc)

/-- The real limit gives the complex one, when the complex mean is the combination `hs` of the real
means. For the comparison mean, `hs` is `hom_height_mean_split`. -/
theorem complexMeanLimit_of_real [BorelSpace V] [IsFiniteMeasureOnCompacts dt]
    {mean : (A → ℂ) → (V → ℝ) → V → ℂ} {meanC : (A → ℂ) → (V → ℂ) → V → ℂ}
    (hs : ∀ φ ψ, Continuous φ → ComplexHeightTest ψ → ∀ v, meanC φ ψ v =
      mean φ (fun x => (ψ x).re) v + mean φ (fun x => (ψ x).im) v * Complex.I)
    (hm : MeanLimit D dt l t mean) : ComplexMeanLimit D dt l t meanC := by
  intro φ ψ hφ hψ
  have h1 := hm φ _ hφ (complex_height_test_re hψ).1 (complex_height_test_re hψ).2
  have h2 := hm φ _ hφ (complex_height_test_im hψ).1 (complex_height_test_im hψ).2
  rw [complex_target_split D dt φ hψ]
  exact (h1.add (h2.mul_const Complex.I)).congr fun i => (hs φ ψ hφ hψ (t i)).symm

end Target

/-! ### Smoothed and translated sums -/

section Smoothing

variable {K P A V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace A]
    [TopologicalSpace A] [MeasurableSpace V] [TopologicalSpace K] [Monoid K] [MeasurableSpace K]
    {D : CountingData P A V} {κ : V →L[ℝ] ℝ} {dt : Measure V} {l : Filter ι} {t : ι → V}

/-- (4.5) and (4.7) for complex ψ give the limit of the smoothed sums for each bump. -/
theorem complex_smoothed_limit {F : SmoothingFamily D κ K} {mean : (A → ℂ) → (V → ℂ) → V → ℂ}
    (hm : ComplexMeanLimit D dt l t mean) (he : ComplexBumpError F l t mean) {μ : Measure K}
    (hμ : μ ∈ F.bumps) {φ : A → ℂ} {ψ : V → ℂ} (hφ : Continuous φ) (hψ : ComplexHeightTest ψ) :
    Tendsto (fun i => ∫ k, complexTransportedSum κ F.h F.orbit φ ψ (t i) k ∂μ) l
      (𝓝 (complexMeanTarget D dt φ ψ)) := by
  have h := (he μ hμ φ ψ hφ hψ.continuous hψ.compact).add (hm φ ψ hφ hψ)
  rw [zero_add] at h
  exact h.congr fun i => sub_add_cancel _ _

omit [TopologicalSpace A] [TopologicalSpace K] [MeasurableSpace K] in
/-- At the identity the transported sum is the sum over rational points of
φ(x) ψ(h(x) − t) / H(x). -/
theorem complex_transported_one {h : K → P → V} {orbit : K → P → A}
    (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x)) (h1 : ∀ x, h 1 x = D.multiheight x)
    (ho : ∀ x, orbit 1 x = D.adelic x) (φ : A → ℂ) (ψ : V → ℂ) (v : V) :
    complexTransportedSum κ h orbit φ ψ v 1 = ∑' x, complexWeight D φ ψ v x := by
  refine tsum_congr fun x => ?_
  rw [h1, ho, hh, Real.exp_neg, Real.exp_log (D.height_pos x), complexWeight]
  ring

/-- Removal of the bump for complex ψ, from (4.5) and (4.7) for real height tests. The bound needed
for the removal is the field `bounded` of the family. -/
theorem complex_translated_limit [CompactSpace A] [ProperSpace V] [LocallyCompactSpace K]
    [OpensMeasurableSpace K] [BorelSpace V] [IsFiniteMeasureOnCompacts dt]
    (F : SmoothingFamily D κ K) (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x))
    {mean : (A → ℂ) → (V → ℝ) → V → ℂ} (hm : MeanLimit D dt l t mean)
    (he : BumpError F l t mean) {φ : A → ℂ} {ψ : V → ℂ} (hφ : Continuous φ)
    (hψ : ComplexHeightTest ψ) :
    Tendsto (fun i => ∑' x, complexWeight D φ ψ (t i) x) l (𝓝 (complexMeanTarget D dt φ ψ)) :=
  tendsto_complexWeight hh (translatedAlong_of_family F hh hm he) hφ hψ.continuous hψ.compact

end Smoothing

/-! ### The comparison mean -/

section Adelic

variable {O Y G Z S Pl A E BU BX PP K : Type*} [Fintype BU] [AddCommGroup BU] [Fintype BX]
    [AddCommGroup BX] [MeasurableSpace A] [TopologicalSpace A] [CompactSpace A]
    [OpensMeasurableSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace (E →L[ℝ] ℝ)] [BorelSpace (E →L[ℝ] ℝ)] [MeasurableSpace Y]
    [MeasurableSpace Z] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [BorelSpace Z] {r : ℕ}
    {D : CountingData PP A (E →L[ℝ] ℝ)} {C : Set E} {dt : Measure (E →L[ℝ] ℝ)}
    {ω : Measure A} {evU : BU → Y → ℂ} {evX : BX → A → ℂ} {j : BX →+ BU}
    (H : AdelicData D C dt ω evX Y Z r)

include H in
omit [CompactSpace A] [OpensMeasurableSpace A] in
/-- The lattice normalization makes dt finite on compact sets. -/
theorem finite_compacts_of_adelicData : IsFiniteMeasureOnCompacts dt := by
  letI := H.haar_dw
  letI := H.haar_da
  refine ⟨fun J hJ => ?_⟩
  have hk : IsCompact (H.chart '' J) := hJ.image H.chart.continuous
  have h1 : dt J = dt.map H.chart (H.chart '' J) := by
    rw [Measure.map_apply H.chart.continuous.measurable hk.measurableSet,
      preimage_image_eq _ H.chart.injective]
  rw [h1, H.lattice, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top
    (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr H.index_pos)) hk.measure_lt_top

/-- **The limit (4.5) for complex ψ** as ⟨L, t⟩ → ∞ for every nonzero L in C. -/
theorem hom_height_mean_limit [FiniteDimensional ℝ Z] :
    ComplexMeanLimit D dt (deepFilter C) id (homHeightMean H) := by
  letI := finite_compacts_of_adelicData H
  exact complexMeanLimit_of_real
    (fun _ _ hφ hψ v => hom_height_mean_split H hφ hψ.continuous hψ.compact v)
    (meanLimit_of_adelicData H)

/-- The limit (4.5) for complex ψ in the range stated in the manuscript: only the boundary
coordinates of t tend to infinity. -/
theorem hom_height_mean_boundary [FiniteDimensional ℝ Z] {ι : Type*} {l : Filter ι}
    {t : ι → (E →L[ℝ] ℝ)} (ht : ∀ i, Tendsto (fun n => t n (H.boundary i)) l atTop) :
    ComplexMeanLimit D dt l t (homHeightMean H) := by
  letI := finite_compacts_of_adelicData H
  letI := H.haar_dw
  letI := H.haar_da
  refine complexMeanLimit_of_real
    (fun _ _ hφ hψ v => hom_height_mean_split H hφ hψ.continuous hψ.compact v)
    (meanLimit_of_untwisted H.chart H.index_pos H.lattice H.measurable_ξ
      (clopen_of_adelicData H) H.restricted H.volume ?_)
  refine tendsto_atTop.mpr fun b => ?_
  change ∀ᶠ n in l, ∀ i, b i ≤ (H.chart (t n)).1 i
  rw [eventually_all]
  intro i
  simpa only [H.coordinate] using (ht i).eventually (eventually_ge_atTop (b i))

/-- (4.5) for complex ψ with the adelic integral written over the Brauer set. -/
theorem hom_height_mean_brauer [FiniteDimensional ℝ Z] {φ : A → ℂ} {ψ : (E →L[ℝ] ℝ) → ℂ}
    (hφ : Continuous φ) (hψ : ComplexHeightTest ψ) :
    Tendsto (homHeightMean H φ ψ) (deepFilter C)
      (𝓝 ((D.beta : ℂ) * (∫ x in brauerSet evX, φ x ∂ω) * ∫ w, ψ w ∂dt)) := by
  rw [← H.restricted]
  exact hom_height_mean_limit H φ ψ hφ hψ

/-! ### Removal of the bump in case (H) -/

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z] [TopologicalSpace K] [Monoid K]
    [MeasurableSpace K] [LocallyCompactSpace K] [OpensMeasurableSpace K]
    {κ : (E →L[ℝ] ℝ) →L[ℝ] ℝ} {φ : A → ℂ} {ψ : (E →L[ℝ] ℝ) → ℂ}

/-- The translated limit (4.1) for complex ψ, from the real estimate (4.7) for the comparison
mean. -/
theorem hom_height_translated_limit (F : SmoothingFamily D κ K)
    (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x))
    (he : BumpError F (deepFilter C) id (comparisonMean H)) (hφ : Continuous φ)
    (hψ : ComplexHeightTest ψ) :
    Tendsto (fun t => ∑' x, complexWeight D φ ψ t x) (deepFilter C)
      (𝓝 (complexMeanTarget D dt φ ψ)) := by
  letI := finite_compacts_of_adelicData H
  exact complex_translated_limit F hh (meanLimit_of_adelicData H) he hφ hψ

variable {τ : O → ℝ} {act : O → G → Y} {chr : O → G → Z} {I : Pl → Set Y} {iso : Pl → O → Prop}
    {h : S → O → G → ℝ} {L : S → E} {c : S → Y → ℝ}

/-- **The translated limit (4.1) for complex ψ** in case (H), from the inputs of
`hom_period_comparison`. Neither (4.5) nor (4.7) is a hypothesis. All hypotheses about height tests
concern real ones. The range of Proposition 15.1 is the case C = Eff(X). -/
theorem hom_height_translated [Finite S] [Countable O]
    (F : SmoothingFamily D κ K) (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x))
    (hi : HomPeriodInputs H.ν H.u act chr I iso h (fun V => homClassPairing H (L V)) c)
    (hL : ∀ V, L V ∈ C ∧ L V ≠ 0) (hb : HomBrauerBridge evU evX H.ξ j) (hx : H.index = 1)
    (hr : HomRamifiedLimit evU j H.ν H.ξ H.u) (hτ : ∀ z, 0 ≤ τ z)
    (horb : ∀ y, HasSum (fun z => (range (act z)).indicator (fun _ => (τ z : ℂ)) y)
      (∑ b, evU b y))
    {P : Measure K → O → Y → Z → ℝ} {mean : Measure K → ℝ}
    (hl : ∀ μ ∈ F.bumps, HomPeriodLimit act chr iso h (P μ) (mean μ))
    (hm : ∀ μ ∈ F.bumps, mean μ = 1)
    (hP : ∀ μ ∈ F.bumps, ∀ z, Measurable (Function.uncurry (P μ z)))
    (hM : ∀ μ ∈ F.bumps, ∃ M, ∀ z g, |P μ z (act z g) (chr z g)| ≤ M)
    (hu : ∀ μ ∈ F.bumps, ∀ (φ : A → ℂ) (g : (E →L[ℝ] ℝ) → ℝ), Continuous φ → Continuous g →
      HasCompactSupport g → ∀ t, ∫ k, transportedSum κ F.h F.orbit φ g t k ∂μ =
        homPeriodSum H τ act (P μ) φ g t)
    (hφ : Continuous φ) (hψ : ComplexHeightTest ψ) :
    Tendsto (fun t => ∑' x, complexWeight D φ ψ t x) (deepFilter C)
      (𝓝 (complexMeanTarget D dt φ ψ)) :=
  hom_height_translated_limit H F hh
    (hom_period_comparison H F hi hL hb hx hr hτ horb hl hm hP hM hu) hφ hψ

end Adelic

end Manin
