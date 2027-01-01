import Manin.HomPeriodComplex

/-! The replacement of periods in (15.1) for a complex height test ψ.

`HomPeriodComplex` treats complex Ψ and φ with a real height test. Here ψ is complex as well, as in
the manuscript. The sum (15.1) and the orbit sum without periods are split into the sums
for Re ψ and Im ψ. Both parts use the same periods, mean, orbit weights, orbits, height chart and
center t. The splitting is proved from absolute convergence, and is not a hypothesis.

Theorem 14.4, Lemma 13.3, Lemmas 14.1 and 14.2, the volume bound (3.1), the deletion bound
(Corollary 3.4), Lang's theorem, Chebotarev's theorem and the unfolded formula (15.1) are not proved
here. The Brauer evaluations, the adelic data, the quotient data of the periods and the measurable
lifts are hypotheses too. The passage from the orbit sum to the comparison mean is not extended to
complex ψ in this file. -/

namespace Manin

open Filter MeasureTheory Set Topology

variable {O Y G Z S Pl : Type*}

section Adelic

variable {A E BU BX : Type*} {PP : Type*} [Fintype BU] [AddCommGroup BU] [Fintype BX]
    [AddCommGroup BX] [MeasurableSpace A] [TopologicalSpace A] [CompactSpace A]
    [OpensMeasurableSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace (E →L[ℝ] ℝ)] [MeasurableSpace Y] [MeasurableSpace Z]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [BorelSpace Z] {r : ℕ}
    {D : CountingData PP A (E →L[ℝ] ℝ)} {C : Set E} {dt : Measure (E →L[ℝ] ℝ)}
    {ω : Measure A} {evU : BU → Y → ℂ} {evX : BX → A → ℂ} {j : BX →+ BU}
    (H : AdelicData D C dt ω evX Y Z r)

/-! ### The two sums for a complex height test -/

/-- The sum (15.1) for complex periods and a complex height test. -/
noncomputable def homHeightSum (τ : O → ℝ) (act : O → G → Y) (P : O → Y → Z → ℂ) (φ : A → ℂ)
    (ψ : (E →L[ℝ] ℝ) → ℂ) (t : E →L[ℝ] ℝ) : ℂ :=
  ∑' z, (τ z : ℂ) * ∫ y in range (act z), ∫ a,
    φ (H.ξ y) * ψ (H.chart.symm ((H.u y, a) - H.chart t)) * P z y a ∂H.da ∂H.ν

/-- The orbit sum without periods for a complex height test. The inner integral is
ψ_D(u(y) − t_D), where ψ_D(w) = ∫ ψ(w, a) da. -/
noncomputable def homHeightOrbitSum (τ : O → ℝ) (Ω : O → Set Y) (φ : A → ℂ)
    (ψ : (E →L[ℝ] ℝ) → ℂ) (t : E →L[ℝ] ℝ) : ℂ :=
  ∑' z, (τ z : ℂ) * ∫ y in Ω z,
    φ (H.ξ y) * ∫ a, ψ (H.chart.symm (H.u y - (H.chart t).1, a)) ∂H.da ∂H.ν

omit [CompactSpace A] [OpensMeasurableSpace A] [BorelSpace Z] in
/-- For a real height test this is the sum `homComplexSum`. -/
theorem hom_height_sum_ofReal (τ : O → ℝ) (act : O → G → Y) (P : O → Y → Z → ℂ) (φ : A → ℂ)
    (g : (E →L[ℝ] ℝ) → ℝ) (t : E →L[ℝ] ℝ) :
    homHeightSum H τ act P φ (fun x => (g x : ℂ)) t = homComplexSum H τ act P φ g t := rfl

omit [CompactSpace A] [OpensMeasurableSpace A] [BorelSpace Z] in
/-- For a real height test this is the orbit sum `homOrbitSum`. -/
theorem hom_height_orbit_ofReal (τ : O → ℝ) (Ω : O → Set Y) (φ : A → ℂ)
    (g : (E →L[ℝ] ℝ) → ℝ) (t : E →L[ℝ] ℝ) :
    homHeightOrbitSum H τ Ω φ (fun x => (g x : ℂ)) t = homOrbitSum H τ Ω φ g t := by
  simp only [homHeightOrbitSum, homOrbitSum, heightMarginal, integral_complex_ofReal]

variable {act : O → G → Y} {chr : O → G → Z} {I : Pl → Set Y} {iso : Pl → O → Prop}
    {h : S → O → G → ℝ} {L : S → E} {c : S → Y → ℝ} {P : O → Y → Z → ℂ} {m : ℂ} {τ : O → ℝ}
    {φ : A → ℂ} {ψ : (E →L[ℝ] ℝ) → ℂ}

omit [CompactSpace A] [OpensMeasurableSpace A] in
/-- With the periods equal to one, the sum (15.1) is the orbit sum with ψ_D, by invariance of da. No
integrability is needed. -/
theorem hom_height_sum_one [FiniteDimensional ℝ Z] (φ : A → ℂ) (ψ : (E →L[ℝ] ℝ) → ℂ)
    (t : E →L[ℝ] ℝ) :
    homHeightSum H τ act (fun _ _ _ => 1) φ ψ t =
      homHeightOrbitSum H τ (fun z => range (act z)) φ ψ t := by
  letI := H.haar_da
  haveI : ProperSpace Z := FiniteDimensional.proper_real Z
  haveI : SecondCountableTopology Z := inferInstance
  simp only [homHeightSum, homHeightOrbitSum, mul_one]
  congr 1
  funext z
  congr 2
  funext y
  rw [integral_const_mul]
  congr 1
  exact integral_sub_right_eq_self
    (fun a => ψ (H.chart.symm (H.u y - (H.chart t).1, a))) (H.chart t).2

/-! ### Absolute convergence and the splitting -/

/-- Convergence of (15.1) for a complex height test: integrability of both iterated integrals,
absolute summability over the orbits, a bound independent of t, and the splitting into the sums for
Re ψ and Im ψ. Of `hi` only the fields `orbit` and `lift` are used. For the norm inside the integrals
see `hom_height_sum_abs`. -/
theorem hom_height_sum_split [Countable O] [FiniteDimensional ℝ Z]
    (hi : HomPeriodInputs H.ν H.u act chr I iso h (fun V => homClassPairing H (L V)) c)
    (hb : HomBrauerBridge evU evX H.ξ j) (hτ : ∀ z, 0 ≤ τ z)
    (horb : ∀ y, HasSum (fun z => (range (act z)).indicator (fun _ => (τ z : ℂ)) y)
      (∑ b, evU b y))
    (hP : ∀ z, Measurable (Function.uncurry (P z)))
    {M : ℝ} (hM : ∀ z g, ‖P z (act z g) (chr z g)‖ ≤ M)
    (hφ : Continuous φ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    ∃ N : ℝ, ∀ t, (∀ z, (∀ y ∈ range (act z), Integrable (fun a =>
          φ (H.ξ y) * ψ (H.chart.symm ((H.u y, a) - H.chart t)) * P z y a) H.da) ∧
        IntegrableOn (fun y => ∫ a,
          φ (H.ξ y) * ψ (H.chart.symm ((H.u y, a) - H.chart t)) * P z y a ∂H.da)
          (range (act z)) H.ν) ∧
      Summable (fun z => (τ z : ℂ) * ∫ y in range (act z), ∫ a,
        φ (H.ξ y) * ψ (H.chart.symm ((H.u y, a) - H.chart t)) * P z y a ∂H.da ∂H.ν) ∧
      ‖homHeightSum H τ act P φ ψ t‖ ≤ N ∧
      homHeightSum H τ act P φ ψ t = homComplexSum H τ act P φ (fun x => (ψ x).re) t +
        homComplexSum H τ act P φ (fun x => (ψ x).im) t * Complex.I := by
  obtain ⟨N₁, h1⟩ := hom_complex_sum_bounded H hi hb hτ horb hP hM hφ
    (Complex.continuous_re.comp hψ) (hc.comp_left Complex.zero_re)
  obtain ⟨N₂, h2⟩ := hom_complex_sum_bounded H hi hb hτ horb hP hM hφ
    (Complex.continuous_im.comp hψ) (hc.comp_left Complex.zero_im)
  simp only [Function.comp_apply] at h1 h2
  refine ⟨N₁ + N₂, fun t => ?_⟩
  obtain ⟨i1, s1, b1⟩ := h1 t
  obtain ⟨i2, s2, b2⟩ := h2 t
  have he (z : O) (y : Y) (a : Z) :
      φ (H.ξ y) * ψ (H.chart.symm ((H.u y, a) - H.chart t)) * P z y a =
        φ (H.ξ y) * ((ψ (H.chart.symm ((H.u y, a) - H.chart t))).re : ℂ) * P z y a +
          φ (H.ξ y) * ((ψ (H.chart.symm ((H.u y, a) - H.chart t))).im : ℂ) * P z y a *
            Complex.I := by
    conv_lhs => rw [← Complex.re_add_im (ψ (H.chart.symm ((H.u y, a) - H.chart t)))]
    ring
  have hin (z : O) (y : Y) (hy : y ∈ range (act z)) :
      ∫ a, φ (H.ξ y) * ψ (H.chart.symm ((H.u y, a) - H.chart t)) * P z y a ∂H.da =
        ∫ a, φ (H.ξ y) * ((ψ (H.chart.symm ((H.u y, a) - H.chart t))).re : ℂ) * P z y a ∂H.da +
          (∫ a, φ (H.ξ y) * ((ψ (H.chart.symm ((H.u y, a) - H.chart t))).im : ℂ) * P z y a ∂H.da) *
            Complex.I := by
    simp only [he]
    rw [integral_add ((i1 z).1 y hy) (((i2 z).1 y hy).mul_const _), integral_mul_const]
  have hterm (z : O) : (τ z : ℂ) * ∫ y in range (act z), ∫ a,
        φ (H.ξ y) * ψ (H.chart.symm ((H.u y, a) - H.chart t)) * P z y a ∂H.da ∂H.ν =
      (τ z : ℂ) * ∫ y in range (act z), ∫ a,
          φ (H.ξ y) * ((ψ (H.chart.symm ((H.u y, a) - H.chart t))).re : ℂ) * P z y a ∂H.da ∂H.ν +
        (τ z : ℂ) * (∫ y in range (act z), ∫ a,
          φ (H.ξ y) * ((ψ (H.chart.symm ((H.u y, a) - H.chart t))).im : ℂ) * P z y a ∂H.da ∂H.ν) *
            Complex.I := by
    rw [setIntegral_congr_fun (hi.orbit z) (hin z),
      integral_add (i1 z).2 ((i2 z).2.mul_const _), integral_mul_const, mul_add, mul_assoc]
  have hsplit : homHeightSum H τ act P φ ψ t = homComplexSum H τ act P φ (fun x => (ψ x).re) t +
      homComplexSum H τ act P φ (fun x => (ψ x).im) t * Complex.I := by
    simp only [homHeightSum, homComplexSum, hterm]
    rw [s1.tsum_add (s2.mul_right _), tsum_mul_right]
  refine ⟨fun z => ⟨fun y hy => ?_, ?_⟩, ?_, ?_, hsplit⟩
  · simp only [he]
    exact ((i1 z).1 y hy).add (((i2 z).1 y hy).mul_const _)
  · exact IntegrableOn.congr_fun ((i1 z).2.add ((i2 z).2.mul_const Complex.I))
      (fun y hy => (hin z y hy).symm) (hi.orbit z)
  · simp only [hterm]
    exact s1.add (s2.mul_right _)
  · rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add b1 ?_)
    rw [norm_mul, Complex.norm_I, mul_one]
    exact b2

/-- Absolute convergence of (15.1), with the norm inside both integrals and a bound independent of
t. Both iterated integrals of the norm are integrals of integrable functions. Of `hi` only the fields
`orbit` and `lift` are used. -/
theorem hom_height_sum_abs [Countable O] [FiniteDimensional ℝ Z]
    (hi : HomPeriodInputs H.ν H.u act chr I iso h (fun V => homClassPairing H (L V)) c)
    (hb : HomBrauerBridge evU evX H.ξ j) (hτ : ∀ z, 0 ≤ τ z)
    (horb : ∀ y, HasSum (fun z => (range (act z)).indicator (fun _ => (τ z : ℂ)) y)
      (∑ b, evU b y))
    (hP : ∀ z, Measurable (Function.uncurry (P z)))
    {M : ℝ} (hM : ∀ z g, ‖P z (act z g) (chr z g)‖ ≤ M)
    (hφ : Continuous φ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    ∃ N : ℝ, ∀ t, (∀ z, (∀ y ∈ range (act z), Integrable (fun a =>
          ‖φ (H.ξ y) * ψ (H.chart.symm ((H.u y, a) - H.chart t)) * P z y a‖) H.da) ∧
        IntegrableOn (fun y => ∫ a,
          ‖φ (H.ξ y) * ψ (H.chart.symm ((H.u y, a) - H.chart t)) * P z y a‖ ∂H.da)
          (range (act z)) H.ν) ∧
      Summable (fun z => τ z * ∫ y in range (act z), ∫ a,
        ‖φ (H.ξ y) * ψ (H.chart.symm ((H.u y, a) - H.chart t)) * P z y a‖ ∂H.da ∂H.ν) ∧
      ∑' z, τ z * ∫ y in range (act z), ∫ a,
        ‖φ (H.ξ y) * ψ (H.chart.symm ((H.u y, a) - H.chart t)) * P z y a‖ ∂H.da ∂H.ν ≤ N := by
  obtain ⟨_, h1⟩ := hom_height_sum_split H hi hb hτ horb hP hM hφ hψ hc
  obtain ⟨N, h2⟩ := hom_height_sum_split H (P := fun z y a => ((‖P z y a‖ : ℝ) : ℂ))
    (φ := fun x => ((‖φ x‖ : ℝ) : ℂ)) (ψ := fun x => ((‖ψ x‖ : ℝ) : ℂ)) (M := M) hi hb hτ horb
    (fun z => Complex.measurable_ofReal.comp (hP z).norm) (fun z g => by simpa using hM z g)
    (Complex.continuous_ofReal.comp hφ.norm) (Complex.continuous_ofReal.comp hψ.norm)
    (hc.norm.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero)
  refine ⟨N, fun t => ?_⟩
  obtain ⟨i2, s2, b2, -⟩ := h2 t
  simp only [homHeightSum, ← Complex.ofReal_mul, ← norm_mul, integral_complex_ofReal] at i2 s2 b2
  rw [← Complex.ofReal_tsum, Complex.norm_real] at b2
  refine ⟨fun z => ⟨fun y hy => (((h1 t).1 z).1 y hy).norm, ?_⟩, Complex.summable_ofReal.mp s2,
    (le_abs_self _).trans b2⟩
  exact (i2 z).2.re

/-- The orbit sum without periods splits in the same way. This is the case of periods equal to
one. Of `hi` only the fields `orbit` and `lift` are used. -/
theorem hom_height_orbit_split [Countable O] [FiniteDimensional ℝ Z]
    (hi : HomPeriodInputs H.ν H.u act chr I iso h (fun V => homClassPairing H (L V)) c)
    (hb : HomBrauerBridge evU evX H.ξ j) (hτ : ∀ z, 0 ≤ τ z)
    (horb : ∀ y, HasSum (fun z => (range (act z)).indicator (fun _ => (τ z : ℂ)) y)
      (∑ b, evU b y))
    (hφ : Continuous φ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (t : E →L[ℝ] ℝ) :
    homHeightOrbitSum H τ (fun z => range (act z)) φ ψ t =
      homOrbitSum H τ (fun z => range (act z)) φ (fun x => (ψ x).re) t +
        homOrbitSum H τ (fun z => range (act z)) φ (fun x => (ψ x).im) t * Complex.I := by
  obtain ⟨_, hs⟩ := hom_height_sum_split H (P := fun _ _ _ => 1) (M := 1) hi hb hτ horb
    (fun _ => measurable_const) (fun _ _ => by simp) hφ hψ hc
  have hone (g : (E →L[ℝ] ℝ) → ℝ) : homComplexSum H τ act (fun _ _ _ => 1) φ g t =
      homOrbitSum H τ (fun z => range (act z)) φ g t := by
    rw [← hom_height_sum_ofReal, hom_height_sum_one, hom_height_orbit_ofReal]
  rw [← hom_height_sum_one, (hs t).2.2.2, hone, hone]

/-! ### Replacement of the periods -/

/-- Replacement of complex periods by their mean in (15.1) for a complex height test, as ⟨L, t⟩ → ∞
for every nonzero L in C, which is the effective cone in the application. It is two applications of `hom_complex_sum_replace`, to
Re ψ and Im ψ. -/
theorem hom_height_sum_replace [Finite S] [Countable O] [FiniteDimensional ℝ Z]
    (hi : HomPeriodInputs H.ν H.u act chr I iso h (fun V => homClassPairing H (L V)) c)
    (hL : ∀ V, L V ∈ C ∧ L V ≠ 0)
    (hr : HomPeriodLimit act chr iso h (fun z y a => (P z y a).re) m.re)
    (hj : HomPeriodLimit act chr iso h (fun z y a => (P z y a).im) m.im)
    (hb : HomBrauerBridge evU evX H.ξ j) (hτ : ∀ z, 0 ≤ τ z)
    (horb : ∀ y, HasSum (fun z => (range (act z)).indicator (fun _ => (τ z : ℂ)) y)
      (∑ b, evU b y))
    (hP : ∀ z, Measurable (Function.uncurry (P z)))
    {M : ℝ} (hM : ∀ z g, ‖P z (act z g) (chr z g)‖ ≤ M)
    (hφ : Continuous φ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Tendsto (fun t => homHeightSum H τ act P φ ψ t -
      m * homHeightOrbitSum H τ (fun z => range (act z)) φ ψ t) (deepFilter C) (𝓝 0) := by
  have h1 := hom_complex_sum_replace H hi hL hr hj hb hτ horb hP hM hφ
    (Complex.continuous_re.comp hψ) (hc.comp_left Complex.zero_re)
  have h2 := hom_complex_sum_replace H hi hL hr hj hb hτ horb hP hM hφ
    (Complex.continuous_im.comp hψ) (hc.comp_left Complex.zero_im)
  have h3 := h1.add (h2.mul_const Complex.I)
  rw [zero_mul, add_zero] at h3
  obtain ⟨_, hs⟩ := hom_height_sum_split H hi hb hτ horb hP hM hφ hψ hc
  refine h3.congr fun t => ?_
  rw [(hs t).2.2.2, hom_height_orbit_split H hi hb hτ horb hφ hψ hc]
  simp only [Function.comp_def]
  ring

end Adelic

/-! ### Quotient periods -/

/-- The use of Corollary 14.6 in (15.1), for complex Ψ ∈ C_c([G]), φ ∈ C(X(𝔸)) and height test
ψ ∈ C_c. Theorem 14.4 enters only for real test functions on [G]. Both sums are on the unfolded
side. -/
theorem hom_model_height_replace [Group G] [MeasurableSpace G] [MeasurableMul₂ G] {X : Type*}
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
    (hτ : ∀ z, 0 ≤ τ z)
    (horb : ∀ y, HasSum (fun z => (range (act z)).indicator (fun _ => (τ z : ℂ)) y)
      (∑ b, evU b y))
    {Ψ : X → ℂ} (hΨ : Continuous Ψ) (hc : HasCompactSupport Ψ) {φ : A → ℂ}
    {ψ : (E →L[ℝ] ℝ) → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ) (hψ' : HasCompactSupport ψ) :
    Tendsto (fun t => homHeightSum H₀ τ act (D.period Ψ) φ ψ t -
      (∫ x, Ψ x ∂dx) * homHeightOrbitSum H₀ τ (fun z => range (act z)) φ ψ t) (deepFilter C)
      (𝓝 0) := by
  have h1 := hom_model_sum_replace D H₀ hi hL hp hσ hl hb hτ horb hΨ hc hφ
    (Complex.continuous_re.comp hψ) (hψ'.comp_left Complex.zero_re)
  have h2 := hom_model_sum_replace D H₀ hi hL hp hσ hl hb hτ horb hΨ hc hφ
    (Complex.continuous_im.comp hψ) (hψ'.comp_left Complex.zero_im)
  have h3 := h1.add (h2.mul_const Complex.I)
  rw [zero_mul, add_zero] at h3
  obtain ⟨K, hK⟩ := hc.exists_bound_of_continuous hΨ
  obtain ⟨_, hs⟩ := hom_height_sum_split H₀ hi hb hτ horb
    (hom_model_measurable D hi.orbit hσ hp hΨ.measurable)
    (fun z g => hom_model_bound D hK z _ _ ⟨g, rfl, rfl⟩) hφ hψ hψ'
  refine h3.congr fun t => ?_
  rw [(hs t).2.2.2, hom_height_orbit_split H₀ hi hb hτ horb hφ hψ hψ']
  simp only [Function.comp_def]
  ring

end Manin
