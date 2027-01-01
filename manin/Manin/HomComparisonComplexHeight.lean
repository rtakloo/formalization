import Manin.HomPeriodComplexHeight

/-! The comparison mean and the estimate (4.7) for a complex height test ψ, in case (H).

`HomPeriodComplexHeight` replaces the periods in (15.1) for complex ψ and stops at the orbit sum.
Here the orbit sum is compared with the complex form of the mean (4.4), and the smoothed sums
with the same mean. The limits come from the theorems for real height tests, applied to Re ψ and
Im ψ. Each splitting is proved: for the integrals over U(𝔸) from the volume bound (3.1), for the
character coordinates from compact support, and for the smoothed sums from finite height windows
and compact support of the bump. Only the orbit identity is integrated against the complex test
directly.

Not proved here, and visible as hypotheses: Lemma 13.3, the ramified half of Proposition 3.1,
Theorem 14.4, the geometric inputs of §14, index one, and the unfolded identity (15.1) for real
height tests. The Brauer evaluations, the measurability, bound and mean of the periods, the quotient
data and the measurable lifts are hypotheses too. The adelic data contain (3.1), the untwisted half
of Proposition 3.1, β = #Br_X and the lattice normalization. A smoothing family contains the local
metric ratios of Lemma 4.1 and a uniform bound for its smoothed sums with φ = 1 and ψ ≥ 0.
Proposition 15.1 is not proved unconditionally. -/

namespace Manin

open Filter MeasureTheory Set Topology

/-! ### Smoothed sums for a complex height test -/

section Smoothing

variable {K P A V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The sum S_t(k) of §4 for a complex height test. -/
noncomputable def complexTransportedSum (κ : V →L[ℝ] ℝ) (h : K → P → V) (orbit : K → P → A)
    (φ : A → ℂ) (ψ : V → ℂ) (t : V) (k : K) : ℂ :=
  ∑' x, (Real.exp (-κ (h k x)) : ℂ) * φ (orbit k x) * ψ (h k x - t)

/-- For a real height test this is `transportedSum`. -/
theorem complex_transported_ofReal (κ : V →L[ℝ] ℝ) (h : K → P → V) (orbit : K → P → A)
    (φ : A → ℂ) (g : V → ℝ) (t : V) (k : K) :
    complexTransportedSum κ h orbit φ (fun x => (g x : ℂ)) t k = transportedSum κ h orbit φ g t k :=
  rfl

variable [MeasurableSpace A] [TopologicalSpace A] [MeasurableSpace V] [TopologicalSpace K]
    [Monoid K] [MeasurableSpace K] {D : CountingData P A V} {κ : V →L[ℝ] ℝ}

/-- The estimate (4.7) for complex height tests, for each bump of the family. -/
def ComplexBumpError (F : SmoothingFamily D κ K) (l : Filter ι) (t : ι → V)
    (mean : (A → ℂ) → (V → ℂ) → V → ℂ) : Prop :=
  ∀ μ ∈ F.bumps, ∀ (φ : A → ℂ) (ψ : V → ℂ), Continuous φ → Continuous ψ →
    HasCompactSupport ψ → Tendsto
      (fun i => (∫ k, complexTransportedSum κ F.h F.orbit φ ψ (t i) k ∂μ) - mean φ ψ (t i)) l (𝓝 0)

/-- The complex estimate contains the real one. -/
theorem bumpError_of_complex {F : SmoothingFamily D κ K} {l : Filter ι} {t : ι → V}
    {mean : (A → ℂ) → (V → ℂ) → V → ℂ} (he : ComplexBumpError F l t mean) :
    BumpError F l t fun φ g => mean φ fun x => (g x : ℂ) :=
  fun μ hμ φ g hφ hg hc => he μ hμ φ (fun x => (g x : ℂ)) hφ (Complex.continuous_ofReal.comp hg)
    (hc.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero)

variable [CompactSpace A] [LocallyCompactSpace K]

omit [MeasurableSpace K] [LocallyCompactSpace K] in
/-- The sum over rational points splits. Both parts are finite sums. -/
theorem complex_transported_split {h : K → P → V} {orbit : K → P → A}
    (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x)) (hr : LocalMetricRatios h orbit)
    (h1 : ∀ x, h 1 x = D.multiheight x) (φ : A → ℂ) {ψ : V → ℂ}
    (hc : HasCompactSupport ψ) (t : V) (k : K) :
    complexTransportedSum κ h orbit φ ψ t k =
      transportedSum κ h orbit φ (fun x => (ψ x).re) t k +
        transportedSum κ h orbit φ (fun x => (ψ x).im) t k * Complex.I := by
  have s1 := hasSum_transportedWeight hh hr h1 φ
    (hc.comp_left (g := Complex.re) Complex.zero_re) t k
  have s2 := hasSum_transportedWeight hh hr h1 φ
    (hc.comp_left (g := Complex.im) Complex.zero_im) t k
  refine Eq.trans (tsum_congr fun x => ?_) (s1.add (s2.mul_right Complex.I)).tsum_eq
  simp only [transportedWeight, Function.comp_apply]
  conv_lhs => rw [← Complex.re_add_im (ψ (h k x - t))]
  ring

/-- The smoothed sum S_{t,μ} splits, for a probability μ carried by a compact set. -/
theorem complex_smoothed_split [OpensMeasurableSpace K] {h : K → P → V} {orbit : K → P → A}
    {act : K × A → A} (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x))
    (ha : Continuous act) (hr : LocalMetricRatios h orbit) (h1 : ∀ x, h 1 x = D.multiheight x)
    (ho : ∀ k x, orbit k x = act (k, D.adelic x)) {μ : Measure K} [IsProbabilityMeasure μ]
    (hs : ∃ L : Set K, IsCompact L ∧ ∀ᵐ k ∂μ, k ∈ L) {φ : A → ℂ} {ψ : V → ℂ}
    (hφ : Continuous φ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (t : V) :
    Integrable (complexTransportedSum κ h orbit φ ψ t) μ ∧
    ∫ k, complexTransportedSum κ h orbit φ ψ t k ∂μ =
      ∫ k, transportedSum κ h orbit φ (fun x => (ψ x).re) t k ∂μ +
        (∫ k, transportedSum κ h orbit φ (fun x => (ψ x).im) t k ∂μ) * Complex.I := by
  obtain ⟨L, hL, hs⟩ := hs
  have i1 := integrable_transportedSum hh ha hr h1 ho hφ
    (Complex.continuous_re.comp hψ) (hc.comp_left Complex.zero_re) hL hs t
  have i2 := integrable_transportedSum hh ha hr h1 ho hφ
    (Complex.continuous_im.comp hψ) (hc.comp_left Complex.zero_im) hL hs t
  simp only [Function.comp_def] at i1 i2
  have he : complexTransportedSum κ h orbit φ ψ t = fun k =>
      transportedSum κ h orbit φ (fun x => (ψ x).re) t k +
        transportedSum κ h orbit φ (fun x => (ψ x).im) t k * Complex.I :=
    funext fun k => complex_transported_split hh hr h1 φ hc t k
  rw [he]
  refine ⟨i1.add (i2.mul_const _), ?_⟩
  rw [integral_add i1 (i2.mul_const _), integral_mul_const]

/-- The estimate (4.7) for real height tests gives it for complex ones, when the complex mean is
the combination `hm` of the real means. For the comparison mean, `hm` is `hom_height_mean_split`. -/
theorem complexBumpError_of_real [OpensMeasurableSpace K] (F : SmoothingFamily D κ K)
    (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x))
    (hs : ∀ μ ∈ F.bumps, ∃ L : Set K, IsCompact L ∧ ∀ᵐ k ∂μ, k ∈ L)
    {l : Filter ι} {t : ι → V} {mean : (A → ℂ) → (V → ℝ) → V → ℂ}
    {meanC : (A → ℂ) → (V → ℂ) → V → ℂ}
    (hm : ∀ φ ψ, Continuous φ → Continuous ψ → HasCompactSupport ψ → ∀ v, meanC φ ψ v =
      mean φ (fun x => (ψ x).re) v + mean φ (fun x => (ψ x).im) v * Complex.I)
    (he : BumpError F l t mean) : ComplexBumpError F l t meanC := by
  intro μ hμ φ ψ hφ hψ hc
  letI := F.probability μ hμ
  have h1 := he μ hμ φ _ hφ (Complex.continuous_re.comp hψ) (hc.comp_left Complex.zero_re)
  have h2 := he μ hμ φ _ hφ (Complex.continuous_im.comp hψ) (hc.comp_left Complex.zero_im)
  have h3 := h1.add (h2.mul_const Complex.I)
  rw [zero_mul, add_zero] at h3
  refine h3.congr fun i => ?_
  rw [(complex_smoothed_split hh F.continuous_act F.ratios F.height_one F.orbit_eq (hs μ hμ)
    hφ hψ hc (t i)).2, hm φ ψ hφ hψ hc]
  simp only [Function.comp_def]
  ring

end Smoothing

/-! ### The comparison mean for a complex height test -/

section Adelic

variable {O Y G Z S Pl A E BU BX PP K : Type*} [Fintype BU] [AddCommGroup BU] [Fintype BX]
    [AddCommGroup BX] [MeasurableSpace A] [TopologicalSpace A] [CompactSpace A]
    [OpensMeasurableSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace (E →L[ℝ] ℝ)] [MeasurableSpace Y] [MeasurableSpace Z]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [BorelSpace Z] {r : ℕ}
    {D : CountingData PP A (E →L[ℝ] ℝ)} {C : Set E} {dt : Measure (E →L[ℝ] ℝ)}
    {ω : Measure A} {evU : BU → Y → ℂ} {evX : BX → A → ℂ} {j : BX →+ BU}
    (H : AdelicData D C dt ω evX Y Z r)

/-- The term of a class in the display after (15.1), with ψ_D(w) = ∫ ψ(w, a) da for complex ψ. -/
noncomputable def homHeightTerm (e : Y → ℂ) (φ : A → ℂ) (ψ : (E →L[ℝ] ℝ) → ℂ)
    (t : E →L[ℝ] ℝ) : ℂ :=
  ∫ y, φ (H.ξ y) * e y * ∫ a, ψ (H.chart.symm (H.u y - (H.chart t).1, a)) ∂H.da ∂H.ν

/-- The comparison mean (4.4) for complex ψ. The factor is β(X)/i_U, and the integral is over the
points of U(𝔸) orthogonal to Br(X). -/
noncomputable def homHeightMean (φ : A → ℂ) (ψ : (E →L[ℝ] ℝ) → ℂ) (t : E →L[ℝ] ℝ) : ℂ :=
  ((D.beta : ℂ) / (H.index : ℂ)) * ∫ y in H.ξ ⁻¹' brauerSet evX,
    φ (H.ξ y) * ∫ a, ψ (H.chart.symm (H.u y - (H.chart t).1, a)) ∂H.da ∂H.ν

omit [Fintype BU] [AddCommGroup BU] [CompactSpace A] [OpensMeasurableSpace A] [BorelSpace Z] in
/-- For a real height test this is `homAdelicTerm`. -/
theorem hom_height_term_ofReal (e : Y → ℂ) (φ : A → ℂ) (g : (E →L[ℝ] ℝ) → ℝ) (t : E →L[ℝ] ℝ) :
    homHeightTerm H e φ (fun x => (g x : ℂ)) t = homAdelicTerm H e φ g t := by
  simp only [homHeightTerm, homAdelicTerm, homWindow, heightMarginal, integral_complex_ofReal]

omit [CompactSpace A] [OpensMeasurableSpace A] [BorelSpace Z] in
/-- For a real height test this is `comparisonMean`. -/
theorem hom_height_mean_ofReal (φ : A → ℂ) (g : (E →L[ℝ] ℝ) → ℝ) (t : E →L[ℝ] ℝ) :
    homHeightMean H φ (fun x => (g x : ℂ)) t = comparisonMean H φ g t := by
  simp only [homHeightMean, comparisonMean, adelicMean, heightMarginal, integral_complex_ofReal]

variable {φ : A → ℂ} {ψ : (E →L[ℝ] ℝ) → ℂ}

omit [CompactSpace A] [OpensMeasurableSpace A] in
/-- The function ψ_D splits, since ψ(w, ·) is continuous with compact support. -/
theorem hom_height_marginal_split (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (w : Fin r → ℝ) :
    ∫ a, ψ (H.chart.symm (w, a)) ∂H.da =
      (heightMarginal H.chart H.da (fun x => (ψ x).re) w : ℂ) +
        (heightMarginal H.chart H.da (fun x => (ψ x).im) w : ℂ) * Complex.I := by
  letI := H.haar_da
  have hk : IsCompact (tsupport (ψ ∘ H.chart.symm)) :=
    hc.comp_homeomorph H.chart.symm.toHomeomorph
  have hi : Integrable (fun a => ψ (H.chart.symm (w, a))) H.da := by
    refine Continuous.integrable_of_hasCompactSupport
      (hψ.comp (H.chart.symm.continuous.comp (continuous_const.prodMk continuous_id)))
      (HasCompactSupport.intro (hk.image continuous_snd) fun a ha => ?_)
    by_contra h
    exact ha ⟨(w, a), subset_closure h, rfl⟩
  have h1 : Integrable (fun a => ((ψ (H.chart.symm (w, a))).re : ℂ)) H.da := hi.re.ofReal
  have h2 : Integrable (fun a => ((ψ (H.chart.symm (w, a))).im : ℂ)) H.da := hi.im.ofReal
  rw [heightMarginal, heightMarginal, ← integral_complex_ofReal, ← integral_complex_ofReal,
    ← integral_mul_const, ← integral_add h1 (h2.mul_const _)]
  simp only [Complex.re_add_im]

/-- Integrability over U(𝔸) of the test with a real marginal, from the volume bound (3.1). -/
theorem hom_height_real_integrable (hφ : Continuous φ) {g : (E →L[ℝ] ℝ) → ℝ} (hg : Continuous g)
    (hc : HasCompactSupport g) (t : E →L[ℝ] ℝ) :
    Integrable (fun y => φ (H.ξ y) *
      (heightMarginal H.chart H.da g (H.u y - (H.chart t).1) : ℂ)) H.ν := by
  letI := H.haar_da
  exact integrable_box_test H.bounded H.measurable_ξ H.measurable_u hφ
    (continuous_heightMarginal H.chart H.da hg hc) (compact_heightMarginal H.chart H.da hc) _

/-- Integrability over U(𝔸) of φ(y) ψ_D(u(y) − t_D) for complex ψ. -/
theorem hom_height_integrable (hφ : Continuous φ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (t : E →L[ℝ] ℝ) :
    Integrable (fun y => φ (H.ξ y) *
      ∫ a, ψ (H.chart.symm (H.u y - (H.chart t).1, a)) ∂H.da) H.ν := by
  have h1 := hom_height_real_integrable H hφ (Complex.continuous_re.comp hψ)
    (hc.comp_left Complex.zero_re) t
  have h2 := hom_height_real_integrable H hφ (Complex.continuous_im.comp hψ)
    (hc.comp_left Complex.zero_im) t
  refine (h1.add (h2.mul_const Complex.I)).congr (Eventually.of_forall fun y => ?_)
  simp only [Pi.add_apply, hom_height_marginal_split H hψ hc, Function.comp_def]
  ring

/-- The comparison mean splits. -/
theorem hom_height_mean_split (hφ : Continuous φ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (t : E →L[ℝ] ℝ) :
    homHeightMean H φ ψ t = comparisonMean H φ (fun x => (ψ x).re) t +
      comparisonMean H φ (fun x => (ψ x).im) t * Complex.I := by
  have h1 := (hom_height_real_integrable H hφ (Complex.continuous_re.comp hψ)
    (hc.comp_left Complex.zero_re) t).restrict (s := H.ξ ⁻¹' brauerSet evX)
  have h2 := (hom_height_real_integrable H hφ (Complex.continuous_im.comp hψ)
    (hc.comp_left Complex.zero_im) t).restrict (s := H.ξ ⁻¹' brauerSet evX)
  simp only [Function.comp_def] at h1 h2
  rw [homHeightMean, comparisonMean, adelicMean, adelicMean, mul_assoc, ← mul_add,
    ← integral_mul_const, ← integral_add h1 (h2.mul_const _)]
  congr 2
  funext y
  rw [hom_height_marginal_split H hψ hc]
  ring

/-- The comparison mean is bounded uniformly in t, as stated after (4.4). -/
theorem hom_height_mean_bounded (hφ : Continuous φ) (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) : ∃ M : ℝ, ∀ t, ‖homHeightMean H φ ψ t‖ ≤ M := by
  obtain ⟨M₁, -, h1⟩ := comparisonMean_bound H hφ (Complex.continuous_re.comp hψ)
    (hc.comp_left Complex.zero_re)
  obtain ⟨M₂, -, h2⟩ := comparisonMean_bound H hφ (Complex.continuous_im.comp hψ)
    (hc.comp_left Complex.zero_im)
  refine ⟨M₁ + M₂, fun t => ?_⟩
  rw [hom_height_mean_split H hφ hψ hc]
  refine (norm_add_le _ _).trans (add_le_add (h1 t) ?_)
  rw [norm_mul, Complex.norm_I, mul_one]
  exact h2 t

/-- The term of each class splits. -/
theorem hom_height_term_split (h : HomBrauerBridge evU evX H.ξ j) (hφ : Continuous φ)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (b : BU) (t : E →L[ℝ] ℝ) :
    homHeightTerm H (evU b) φ ψ t = homAdelicTerm H (evU b) φ (fun x => (ψ x).re) t +
      homAdelicTerm H (evU b) φ (fun x => (ψ x).im) t * Complex.I := by
  letI := H.haar_da
  have h1 := hom_brauer_integrable h H.bounded H.measurable_ξ H.measurable_u hφ
    (continuous_heightMarginal H.chart H.da (Complex.continuous_re.comp hψ)
      (hc.comp_left Complex.zero_re))
    (compact_heightMarginal H.chart H.da (hc.comp_left Complex.zero_re)) b (H.chart t).1
  have h2 := hom_brauer_integrable h H.bounded H.measurable_ξ H.measurable_u hφ
    (continuous_heightMarginal H.chart H.da (Complex.continuous_im.comp hψ)
      (hc.comp_left Complex.zero_im))
    (compact_heightMarginal H.chart H.da (hc.comp_left Complex.zero_im)) b (H.chart t).1
  simp only [Function.comp_def] at h1 h2
  rw [homHeightTerm, homAdelicTerm, homAdelicTerm, homWindow, homWindow,
    ← integral_mul_const, ← integral_add h1 (h2.mul_const _)]
  congr 1
  funext y
  rw [hom_height_marginal_split H hψ hc]
  ring

/-! ### From the orbit sum to the comparison mean -/

/-- The sum over Br_U is the index times the comparison mean plus the classes outside Br_X, for
each t. The equality β = #Br_X is the field `card` of the adelic data. -/
theorem hom_height_brauer_split (h : HomBrauerBridge evU evX H.ξ j) (hφ : Continuous φ)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (t : E →L[ℝ] ℝ) :
    ∑ b, homHeightTerm H (evU b) φ ψ t = (H.index : ℂ) * homHeightMean H φ ψ t +
      ∑ b ∈ homNonextending j, homHeightTerm H (evU b) φ ψ t := by
  have h1 := hom_brauer_adelic_split H h hφ (Complex.continuous_re.comp hψ)
    (hc.comp_left Complex.zero_re) t
  have h2 := hom_brauer_adelic_split H h hφ (Complex.continuous_im.comp hψ)
    (hc.comp_left Complex.zero_im) t
  simp only [Function.comp_def] at h1 h2
  simp only [hom_height_term_split H h hφ hψ hc, hom_height_mean_split H hφ hψ hc,
    Finset.sum_add_distrib, ← Finset.sum_mul, h1, h2]
  ring

/-- The reduction of the Br_U sum to the comparison mean as ⟨L, t⟩ → ∞ for every nonzero L in C. It
is `hom_brauer_adelic_reduction` for Re ψ and Im ψ. -/
theorem hom_height_brauer_reduction (h : HomBrauerBridge evU evX H.ξ j)
    (hr : HomRamifiedLimit evU j H.ν H.ξ H.u) (hφ : Continuous φ) (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) :
    Tendsto (fun t => ∑ b, homHeightTerm H (evU b) φ ψ t -
      (H.index : ℂ) * homHeightMean H φ ψ t) (deepFilter C) (𝓝 0) := by
  have h1 := hom_brauer_adelic_reduction H h hr hφ (Complex.continuous_re.comp hψ)
    (hc.comp_left Complex.zero_re)
  have h2 := hom_brauer_adelic_reduction H h hr hφ (Complex.continuous_im.comp hψ)
    (hc.comp_left Complex.zero_im)
  have h3 := h1.add (h2.mul_const Complex.I)
  rw [zero_mul, add_zero] at h3
  refine h3.congr fun t => ?_
  simp only [hom_height_term_split H h hφ hψ hc, hom_height_mean_split H hφ hψ hc,
    Finset.sum_add_distrib, ← Finset.sum_mul, Function.comp_def]
  ring

variable {τ : O → ℝ}

/-- The identity of Lemma 13.3, supplied as `horb`, turns the orbit sum for complex ψ into the Br_U
sum. The sum over the orbits converges. -/
theorem hom_height_orbit_terms [Countable O] (h : HomBrauerBridge evU evX H.ξ j)
    {Ω : O → Set Y} (hτ : ∀ z, 0 ≤ τ z) (hΩ : ∀ z, MeasurableSet (Ω z))
    (horb : ∀ y, HasSum (fun z => (Ω z).indicator (fun _ => (τ z : ℂ)) y) (∑ b, evU b y))
    (hφ : Continuous φ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (t : E →L[ℝ] ℝ) :
    HasSum (fun z => (τ z : ℂ) * ∫ y in Ω z,
        φ (H.ξ y) * ∫ a, ψ (H.chart.symm (H.u y - (H.chart t).1, a)) ∂H.da ∂H.ν)
      (∑ b, homHeightTerm H (evU b) φ ψ t) ∧
    homHeightOrbitSum H τ Ω φ ψ t = ∑ b, homHeightTerm H (evU b) φ ψ t := by
  have hs := hom_brauer_orbit_sum h hτ hΩ horb (hom_height_integrable H hφ hψ hc t)
  have he : ∑ b, ∫ y, (φ (H.ξ y) * ∫ a, ψ (H.chart.symm (H.u y - (H.chart t).1, a)) ∂H.da) *
      evU b y ∂H.ν = ∑ b, homHeightTerm H (evU b) φ ψ t :=
    Finset.sum_congr rfl fun b _ => integral_congr_ae
      (Eventually.of_forall fun y => mul_right_comm _ _ _)
  rw [he] at hs
  exact ⟨hs, hs.tsum_eq⟩

/-- The step from the orbit sum to the comparison mean for complex ψ. -/
theorem hom_height_orbit_mean [Countable O] (h : HomBrauerBridge evU evX H.ξ j)
    (hr : HomRamifiedLimit evU j H.ν H.ξ H.u) {Ω : O → Set Y} (hτ : ∀ z, 0 ≤ τ z)
    (hΩ : ∀ z, MeasurableSet (Ω z))
    (horb : ∀ y, HasSum (fun z => (Ω z).indicator (fun _ => (τ z : ℂ)) y) (∑ b, evU b y))
    (hφ : Continuous φ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Tendsto (fun t => homHeightOrbitSum H τ Ω φ ψ t - (H.index : ℂ) * homHeightMean H φ ψ t)
      (deepFilter C) (𝓝 0) :=
  (hom_height_brauer_reduction H h hr hφ hψ hc).congr fun t => by
    rw [(hom_height_orbit_terms H h hτ hΩ horb hφ hψ hc t).2]

variable {act : O → G → Y} {chr : O → G → Z} {I : Pl → Set Y} {iso : Pl → O → Prop}
    {h : S → O → G → ℝ} {L : S → E} {c : S → Y → ℝ}

/-- The sum (15.1) for complex periods with mean m and complex ψ, compared with the mean (4.4).
It joins `hom_height_sum_replace` and `hom_height_orbit_mean`. -/
theorem hom_height_sum_mean [Finite S] [Countable O] [FiniteDimensional ℝ Z]
    {P : O → Y → Z → ℂ} {m : ℂ}
    (hi : HomPeriodInputs H.ν H.u act chr I iso h (fun V => homClassPairing H (L V)) c)
    (hL : ∀ V, L V ∈ C ∧ L V ≠ 0)
    (hl : HomPeriodLimit act chr iso h (fun z y a => (P z y a).re) m.re)
    (hl' : HomPeriodLimit act chr iso h (fun z y a => (P z y a).im) m.im)
    (hb : HomBrauerBridge evU evX H.ξ j) (hr : HomRamifiedLimit evU j H.ν H.ξ H.u)
    (hτ : ∀ z, 0 ≤ τ z)
    (horb : ∀ y, HasSum (fun z => (range (act z)).indicator (fun _ => (τ z : ℂ)) y)
      (∑ b, evU b y))
    (hP : ∀ z, Measurable (Function.uncurry (P z)))
    {M : ℝ} (hM : ∀ z g, ‖P z (act z g) (chr z g)‖ ≤ M)
    (hφ : Continuous φ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Tendsto (fun t => homHeightSum H τ act P φ ψ t -
      m * ((H.index : ℂ) * homHeightMean H φ ψ t)) (deepFilter C) (𝓝 0) := by
  have h1 := hom_height_sum_replace H hi hL hl hl' hb hτ horb hP hM hφ hψ hc
  have h2 := (hom_height_orbit_mean H hb hr hτ hi.orbit horb hφ hψ hc).const_mul m
  have h3 := h1.add h2
  rw [mul_zero, add_zero] at h3
  refine h3.congr fun t => ?_
  ring

/-! ### The estimate (4.7) -/

variable [TopologicalSpace K] [Monoid K] [MeasurableSpace K] [LocallyCompactSpace K]
    [OpensMeasurableSpace K] {κ : (E →L[ℝ] ℝ) →L[ℝ] ℝ}

/-- The estimate (4.7) for complex ψ, from the one for real height tests. -/
theorem hom_height_bumpError (F : SmoothingFamily D κ K)
    (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x))
    (hs : ∀ μ ∈ F.bumps, ∃ B : Set K, IsCompact B ∧ ∀ᵐ k ∂μ, k ∈ B)
    (he : BumpError F (deepFilter C) id (comparisonMean H)) :
    ComplexBumpError F (deepFilter C) id (homHeightMean H) :=
  complexBumpError_of_real F hh hs (fun _ _ hφ hψ hc v => hom_height_mean_split H hφ hψ hc v) he

/-- The estimate (4.7) in case (H) for complex ψ. All hypotheses about height tests, among them the
unfolded identity `hu`, concern real tests. The bump is real, so its periods are real. The range of
Proposition 15.1 is the case C = Eff(X). -/
theorem hom_height_comparison [Finite S] [Countable O] [FiniteDimensional ℝ Z]
    (F : SmoothingFamily D κ K) (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x))
    (hs : ∀ μ ∈ F.bumps, ∃ B : Set K, IsCompact B ∧ ∀ᵐ k ∂μ, k ∈ B)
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
        homPeriodSum H τ act (P μ) φ g t) :
    ComplexBumpError F (deepFilter C) id (homHeightMean H) :=
  hom_height_bumpError H F hh hs
    (hom_period_comparison H F hi hL hb hx hr hτ horb hl hm hP hM hu)

/-- The first assertion of Proposition 15.1 for complex ψ: for one bump and fixed tests the
smoothed sums are bounded uniformly in t. No `SmoothingFamily` is used, since that structure
contains such a bound. Of `hi` only the fields `orbit` and `lift` are used. -/
theorem hom_height_smoothed_bounded [Countable O] [FiniteDimensional ℝ Z]
    {hk : K → PP → (E →L[ℝ] ℝ)} {orbit : K → PP → A} {move : K × A → A}
    (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x)) (ha : Continuous move)
    (hq : LocalMetricRatios hk orbit) (h1 : ∀ x, hk 1 x = D.multiheight x)
    (ho : ∀ k x, orbit k x = move (k, D.adelic x)) {μ : Measure K} [IsProbabilityMeasure μ]
    (hs : ∃ B : Set K, IsCompact B ∧ ∀ᵐ k ∂μ, k ∈ B)
    (hi : HomPeriodInputs H.ν H.u act chr I iso h (fun V => homClassPairing H (L V)) c)
    (hb : HomBrauerBridge evU evX H.ξ j) (hτ : ∀ z, 0 ≤ τ z)
    (horb : ∀ y, HasSum (fun z => (range (act z)).indicator (fun _ => (τ z : ℂ)) y)
      (∑ b, evU b y))
    {P : O → Y → Z → ℝ} (hP : ∀ z, Measurable (Function.uncurry (P z)))
    {M : ℝ} (hM : ∀ z g, |P z (act z g) (chr z g)| ≤ M)
    (hu : ∀ (φ : A → ℂ) (g : (E →L[ℝ] ℝ) → ℝ), Continuous φ → Continuous g →
      HasCompactSupport g → ∀ t, ∫ k, transportedSum κ hk orbit φ g t k ∂μ =
        homPeriodSum H τ act P φ g t)
    (hφ : Continuous φ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    ∃ N : ℝ, ∀ t, ‖∫ k, complexTransportedSum κ hk orbit φ ψ t k ∂μ‖ ≤ N := by
  have c1 : Continuous fun x => (ψ x).re := Complex.continuous_re.comp hψ
  have c2 : Continuous fun x => (ψ x).im := Complex.continuous_im.comp hψ
  have k1 : HasCompactSupport fun x => (ψ x).re := hc.comp_left (g := Complex.re) Complex.zero_re
  have k2 : HasCompactSupport fun x => (ψ x).im := hc.comp_left (g := Complex.im) Complex.zero_im
  obtain ⟨N₁, b1⟩ := hom_period_sum_bounded H hi hb hτ horb hP hM hφ c1 k1
  obtain ⟨N₂, b2⟩ := hom_period_sum_bounded H hi hb hτ horb hP hM hφ c2 k2
  refine ⟨N₁ + N₂, fun t => ?_⟩
  rw [(complex_smoothed_split hh ha hq h1 ho hs hφ hψ hc t).2, hu φ _ hφ c1 k1, hu φ _ hφ c2 k2]
  refine (norm_add_le _ _).trans (add_le_add (b1 t).2.2 ?_)
  rw [norm_mul, Complex.norm_I, mul_one]
  exact (b2 t).2.2

end Adelic

/-! ### Quotient periods -/

/-- The sum (15.1) with the periods of complex Ψ ∈ C_c([G]), compared with the mean (4.4) for
complex φ and ψ. It joins `hom_model_height_replace` and `hom_height_orbit_mean`. -/
theorem hom_model_height_mean {O Y G Z S Pl : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {H Q : O → Type*}
    [∀ z, Group (H z)] [∀ z, MeasurableSpace (Q z)] {p : G → X} {act : O → G → Y}
    {chr : O → G → Z} {dx : Measure X} {iso : Pl → O → Prop} {h : S → O → G → ℝ}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Y] [MeasurableSpace Z]
    [BorelSpace Z] (D : HomPeriodModel act chr p H Q)
    {A E BU BX PP : Type*} [Fintype BU] [AddCommGroup BU] [Fintype BX]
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
    (hr : HomRamifiedLimit evU j H₀.ν H₀.ξ H₀.u) (hτ : ∀ z, 0 ≤ τ z)
    (horb : ∀ y, HasSum (fun z => (range (act z)).indicator (fun _ => (τ z : ℂ)) y)
      (∑ b, evU b y))
    {Ψ : X → ℂ} (hΨ : Continuous Ψ) (hc : HasCompactSupport Ψ) {φ : A → ℂ}
    {ψ : (E →L[ℝ] ℝ) → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ) (hψ' : HasCompactSupport ψ) :
    Tendsto (fun t => homHeightSum H₀ τ act (D.period Ψ) φ ψ t -
      (∫ x, Ψ x ∂dx) * ((H₀.index : ℂ) * homHeightMean H₀ φ ψ t)) (deepFilter C) (𝓝 0) := by
  have h1 := hom_model_height_replace D H₀ hi hL hp hσ hl hb hτ horb hΨ hc hφ hψ hψ'
  have h2 := (hom_height_orbit_mean H₀ hb hr hτ hi.orbit horb hφ hψ hψ').const_mul (∫ x, Ψ x ∂dx)
  have h3 := h1.add h2
  rw [mul_zero, add_zero] at h3
  refine h3.congr fun t => ?_
  ring

end Manin
