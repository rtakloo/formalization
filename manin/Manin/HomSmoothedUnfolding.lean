import Manin.BumpFamily
import Manin.HomApply
import Manin.HomPeriodComplex
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The unfolded identity (15.1) for the smoothed sums, for real height tests.

`hom_period_comparison` takes this identity as the hypothesis `hu`. Here it is derived from data for
the quotients: the decomposition of the rational points into orbits, the compatibility of heights,
and for each orbit a fundamental domain for G_z(F) with the disintegration (13.5) of Haar measure.

The steps are the following. The bump is periodized over G(F), and the sum over G(F) is split into
cosets of G_z(F). This is (13.8), summed over the orbits. Then Proposition 13.1, in the form
`hom_apply_integral`, is applied on each orbit. The sum over points and orbits is interchanged with
the integrals by an explicit majorant, which follows from the finite height windows and the compact
support of the bump.

Not proved here, and visible as hypotheses: the existence of the sections and fundamental domains on
the actual groups, the measure identity (13.5), the height compatibility, measurability, left
invariance of dg, and positivity of the stabilizer masses. The last section verifies all of them in
a model on ℝ³. -/

namespace Manin

open Filter MeasureTheory Set Topology
open scoped ENNReal

/-! ### Rational orbits and cosets -/

section Orbits

variable {G O P : Type*} [Group G]

/-- The rational points as a union of orbits of Γ = G(F). `pt z γ` is z·γ for the representative z
and `Γz z` is G_z(F). Two such points agree exactly when they have the same representative and γ'γ⁻¹
∈ G_z(F). -/
structure HomRationalOrbits (Γ : Subgroup G) (Γz : O → Subgroup G) (pt : O → Γ → P) : Prop where
  le : ∀ z, Γz z ≤ Γ
  cover : ∀ x, ∃ z γ, pt z γ = x
  fiber : ∀ z z' γ γ', pt z γ = pt z' γ' ↔ z = z' ∧ (γ' : G) * (γ : G)⁻¹ ∈ Γz z

variable {Γ : Subgroup G} {Γz : O → Subgroup G} {pt : O → Γ → P}

/-- The representative z of the orbit of a rational point x. -/
noncomputable def HomRationalOrbits.index (h : HomRationalOrbits Γ Γz pt) (x : P) : O :=
  (h.cover x).choose

/-- An element γ of G(F) with z·γ = x. -/
noncomputable def HomRationalOrbits.rep (h : HomRationalOrbits Γ Γz pt) (x : P) : Γ :=
  (h.cover x).choose_spec.choose

/-- The chosen pair represents x. -/
theorem hom_rep_point (h : HomRationalOrbits Γ Γz pt) (x : P) : pt (h.index x) (h.rep x) = x :=
  (h.cover x).choose_spec.choose_spec

/-- G_z(F) acts trivially on z. -/
theorem hom_point_shift (h : HomRationalOrbits Γ Γz pt) (z : O) (γ : Γ) (δ : Γz z) :
    pt z (Subgroup.inclusion (h.le z) δ * γ) = pt z γ :=
  ((h.fiber z z γ _).mpr ⟨rfl, by simp⟩).symm

/-- The coset decomposition G(F) = ⊔ G_z(F)γ for all orbits at once: a pair (x, δ) with δ ∈ G_z(F)
corresponds to (z, δγ), where x = z·γ. -/
noncomputable def homCosetEquiv (h : HomRationalOrbits Γ Γz pt) :
    (Σ x : P, Γz (h.index x)) ≃ O × Γ :=
  Equiv.ofBijective
    (fun w => (h.index w.1, Subgroup.inclusion (h.le _) w.2 * h.rep w.1)) <| by
  constructor
  · rintro ⟨x, δ⟩ ⟨x', δ'⟩ he
    have h1 : h.index x = h.index x' := congrArg Prod.fst he
    have h2 : Subgroup.inclusion (h.le _) δ * h.rep x =
      Subgroup.inclusion (h.le _) δ' * h.rep x' := congrArg Prod.snd he
    have hx : x = x' := by
      rw [← hom_rep_point h x, ← hom_rep_point h x', ← hom_point_shift h _ (h.rep x) δ,
        ← hom_point_shift h _ (h.rep x') δ', h2, h1]
    subst hx
    have h3 := Subgroup.inclusion_injective (h.le _) (mul_right_cancel h2)
    rw [h3]
  · rintro ⟨z, γ⟩
    obtain ⟨hz, hm⟩ := (h.fiber (h.index (pt z γ)) z (h.rep (pt z γ)) γ).mp
      (hom_rep_point h (pt z γ))
    refine ⟨⟨pt z γ, ⟨_, hm⟩⟩, Prod.ext hz (Subtype.ext ?_)⟩
    simp

end Orbits

section Unfold

variable {G O P : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] {dg : Measure G}
    [dg.IsMulLeftInvariant] {Γ : Subgroup G} [Countable Γ] {Γz : O → Subgroup G}
    {pt : O → Γ → P} {dom : O → Set G}

omit [MeasurableSpace G] [MeasurableMul₂ G] in
/-- G_z(F) is countable. -/
theorem hom_countable_stabilizer (h : HomRationalOrbits Γ Γz pt) (z : O) : Countable (Γz z) :=
  (Subgroup.inclusion_injective (h.le z)).countable

omit [MeasurableSpace G] [MeasurableMul₂ G] [Countable Γ] in
/-- The function of g attached to z is invariant on the left under G_z(F), since the summand depends
only on the point z·γ. This is not a hypothesis. -/
theorem hom_local_invariant {R : Type*} (h : HomRationalOrbits Γ Γz pt) {F : O → G → R}
    {w : P → G → R} (hw : ∀ z (γ : Γ) k, w (pt z γ) k = F z (γ * k)) (z : O) (δ : Γz z) (g : G) :
    F z ((δ : G) * g) = F z g := by
  have h1 := hw z (Subgroup.inclusion (h.le z) δ * 1) g
  have h2 := hw z 1 g
  rw [hom_point_shift h, h2] at h1
  simpa using h1.symm

/-- Unfolding for nonnegative functions, term by term over the points. The sum over G(F) of
integrals over the domains of G_z(F) is the sum over the rational points of integrals over G(𝔸). -/
theorem hom_unfold_lintegral (h : HomRationalOrbits Γ Γz pt)
    (hd : ∀ z, IsFundamentalDomain (Γz z) (dom z) dg) {F : O → G → ℝ≥0∞} {w : P → G → ℝ≥0∞}
    (hw : ∀ z (γ : Γ) k, w (pt z γ) k = F z (γ * k)) (ρ : G → ℝ≥0∞) :
    ∑' z, ∑' γ : Γ, ∫⁻ g in dom z, F z g * ρ ((γ : G)⁻¹ * g) ∂dg =
      ∑' x, ∫⁻ k, w x k * ρ k ∂dg := by
  rw [← ENNReal.tsum_prod (f := fun z (γ : Γ) => ∫⁻ g in dom z, F z g * ρ ((γ : G)⁻¹ * g) ∂dg),
    ← (homCosetEquiv h).tsum_eq, ENNReal.tsum_sigma (fun x δ =>
      ∫⁻ g in dom (homCosetEquiv h ⟨x, δ⟩).1, F (homCosetEquiv h ⟨x, δ⟩).1 g *
        ρ (((homCosetEquiv h ⟨x, δ⟩).2 : G)⁻¹ * g) ∂dg)]
  refine tsum_congr fun x => ?_
  haveI := hom_countable_stabilizer h (h.index x)
  have h1 := (hd (h.index x)).lintegral_eq_tsum' fun g =>
    F (h.index x) g * ρ ((h.rep x : G)⁻¹ * g)
  have h2 := lintegral_mul_left_eq_self (μ := dg) (fun g =>
    F (h.index x) g * ρ ((h.rep x : G)⁻¹ * g)) (h.rep x : G)
  have h3 (k : G) : w x k = F (h.index x) (h.rep x * k) := by
    have h5 := hw (h.index x) (h.rep x) k
    rwa [hom_rep_point h x] at h5
  simp only [inv_mul_cancel_left, ← h3] at h2
  rw [h2, h1]
  refine tsum_congr fun δ => lintegral_congr fun g => ?_
  have h4 := hom_local_invariant h hw (h.index x) δ⁻¹ g
  rw [Subgroup.smul_def, smul_eq_mul, h4]
  simp [homCosetEquiv, mul_assoc]

omit [MeasurableSpace G] [MeasurableMul₂ G] [Countable Γ] in
/-- The real periodization is the one with values in [0, ∞], where that is finite, and 0 elsewhere.
-/
theorem hom_periodize_toReal {ρ : G → ℝ} (h0 : ∀ g, 0 ≤ ρ g) (g : G) :
    (∑' γ : Γ, ENNReal.ofReal (ρ (γ * g))).toReal = ∑' γ : Γ, ρ (γ * g) := by
  rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
  exact tsum_congr fun γ => ENNReal.toReal_ofReal (h0 _)

/-- The periodization is measurable. -/
theorem hom_periodize_measurable {ρ : G → ℝ} (hρ : Measurable ρ) (h0 : ∀ g, 0 ≤ ρ g) :
    Measurable fun g => ∑' γ : Γ, ρ (γ * g) := by
  simp only [← hom_periodize_toReal h0]
  exact (Measurable.ennreal_tsum fun γ : Γ =>
    (hρ.comp (measurable_const_mul (γ : G))).ennreal_ofReal).ennreal_toReal

omit [MeasurableSpace G] [MeasurableMul₂ G] [Countable Γ] in
/-- The function Ψ_ϱ(g) = Σ ϱ(γg) on G(F)\G(𝔸). -/
noncomputable def homPeriodize (Γ : Subgroup G) (ρ : G → ℝ) :
    Quotient (QuotientGroup.rightRel Γ) → ℝ :=
  Quotient.lift (fun k => ∑' γ : Γ, ρ (γ * k)) fun k k' hk => by
    have h1 : k' * k⁻¹ ∈ Γ := QuotientGroup.rightRel_apply.mp hk
    exact ((Equiv.mulRight (⟨k' * k⁻¹, h1⟩ : Γ)).tsum_eq fun γ : Γ => ρ (γ * k)).symm.trans
      (tsum_congr fun γ => by simp [mul_assoc])

/-- The unfolding (13.8) summed over the orbits, for complex functions. The only analytic hypothesis
is that the total absolute integral over the points is finite. It gives the integrability of each
unfolded function, the absolute convergence over the orbits, and the identity. -/
theorem hom_unfold_complex (h : HomRationalOrbits Γ Γz pt)
    (hd : ∀ z, IsFundamentalDomain (Γz z) (dom z) dg) {f : O → G → ℂ} {w : P → G → ℂ}
    (hw : ∀ z (γ : Γ) k, w (pt z γ) k = f z (γ * k)) (hf : ∀ z, Measurable (f z)) {ρ : G → ℝ}
    (hρ : Measurable ρ) (h0 : ∀ g, 0 ≤ ρ g)
    (hfin : ∑' x, ∫⁻ k, ‖w x k‖ₑ * ENNReal.ofReal (ρ k) ∂dg ≠ ∞) :
    (∀ z, IntegrableOn (fun g => f z g * ((∑' γ : Γ, ρ (γ * g) : ℝ) : ℂ)) (dom z) dg) ∧
    Summable (fun z => ∫ g in dom z, f z g * ((∑' γ : Γ, ρ (γ * g) : ℝ) : ℂ) ∂dg) ∧
    ∑' x, ∫ k, w x k * (ρ k : ℂ) ∂dg =
      ∑' z, ∫ g in dom z, f z g * ((∑' γ : Γ, ρ (γ * g) : ℝ) : ℂ) ∂dg := by
  have hE := hom_unfold_lintegral h hd (F := fun z g => ‖f z g‖ₑ) (w := fun x k => ‖w x k‖ₑ)
    (fun z γ k => by simp only [hw]) fun g => ENNReal.ofReal (ρ g)
  rw [← hE] at hfin
  have hn (a : ℂ) (b : ℝ) (hb : 0 ≤ b) : ‖a * (b : ℂ)‖ₑ = ‖a‖ₑ * ENNReal.ofReal b := by
    rw [enorm_mul, ← ofReal_norm_eq_enorm (b : ℂ), Complex.norm_real, Real.norm_of_nonneg hb]
  let a : O × Γ → ℂ := fun p => ∫ g in dom p.1, f p.1 g * (ρ ((p.2 : G)⁻¹ * g) : ℂ) ∂dg
  let A : O × Γ → ℝ≥0∞ := fun p =>
    ∫⁻ g in dom p.1, ‖f p.1 g‖ₑ * ENNReal.ofReal (ρ ((p.2 : G)⁻¹ * g)) ∂dg
  have hA : ∑' p, A p ≠ ∞ := by rwa [ENNReal.tsum_prod (f := fun z (γ : Γ) => A (z, γ))]
  have hm (z : O) (γ : Γ) : Measurable fun g => f z g * (ρ ((γ : G)⁻¹ * g) : ℂ) :=
    (hf z).mul (Complex.measurable_ofReal.comp (hρ.comp (measurable_const_mul _)))
  have haA (p : O × Γ) : ‖a p‖ ≤ (A p).toReal := by
    rw [← toReal_enorm]
    refine ENNReal.toReal_mono (ENNReal.ne_top_of_tsum_ne_top hA p) ?_
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    exact lintegral_congr fun g => hn _ _ (h0 _)
  have ha : Summable a := Summable.of_norm_bounded _ (ENNReal.summable_toReal hA) haA
  have hz (z : O) : ∑' γ : Γ, A (z, γ) ≠ ∞ := ENNReal.ne_top_of_tsum_ne_top hfin z
  have hinv (g : G) : ∑' γ : Γ, ρ ((γ : G)⁻¹ * g) = ∑' γ : Γ, ρ (γ * g) :=
    (Equiv.inv Γ).tsum_eq fun γ : Γ => ρ (γ * g)
  have hinv' (g : G) : ∑' γ : Γ, ENNReal.ofReal (ρ ((γ : G)⁻¹ * g)) =
      ∑' γ : Γ, ENNReal.ofReal (ρ (γ * g)) :=
    (Equiv.inv Γ).tsum_eq fun γ : Γ => ENNReal.ofReal (ρ (γ * g))
  have hsum (g : G) := hom_periodize_toReal (Γ := Γ) h0 g
  have hmΨ := hom_periodize_measurable (Γ := Γ) hρ h0
  have hγ (z : O) : ∑' γ : Γ, a (z, γ) =
      ∫ g in dom z, f z g * ((∑' γ : Γ, ρ (γ * g) : ℝ) : ℂ) ∂dg := by
    have h1 := integral_tsum (μ := dg.restrict (dom z))
      (f := fun (γ : Γ) g => f z g * (ρ ((γ : G)⁻¹ * g) : ℂ))
      (fun γ => (hm z γ).aestronglyMeasurable) (by
        refine ne_of_eq_of_ne (tsum_congr fun γ => lintegral_congr fun g => ?_) (hz z)
        exact hn _ _ (h0 _))
    refine h1.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun g => ?_))
    simp only [tsum_mul_left, ← Complex.ofReal_tsum, hinv]
  refine ⟨fun z => ⟨((hf z).mul (Complex.measurable_ofReal.comp hmΨ)).aestronglyMeasurable, ?_⟩,
    ?_, ?_⟩
  · refine lt_of_le_of_lt ?_ (hz z).lt_top
    have h1 : ∑' γ : Γ, A (z, γ) =
        ∫⁻ g in dom z, ‖f z g‖ₑ * ∑' γ : Γ, ENNReal.ofReal (ρ (γ * g)) ∂dg := by
      have h2 := lintegral_tsum (μ := dg.restrict (dom z))
        (f := fun (γ : Γ) g => ‖f z g‖ₑ * ENNReal.ofReal (ρ ((γ : G)⁻¹ * g)))
        fun γ => ((hf z).enorm.mul
          (hρ.comp (measurable_const_mul ((γ : G)⁻¹))).ennreal_ofReal).aemeasurable
      refine h2.symm.trans (lintegral_congr fun g => ?_)
      rw [ENNReal.tsum_mul_left, hinv']
    rw [h1]
    refine lintegral_mono fun g => ?_
    rw [hn _ _ (tsum_nonneg fun _ => h0 _), ← hsum]
    exact mul_le_mul_left' ENNReal.ofReal_toReal_le _
  · simpa only [hγ] using ha.prod
  · simp only [← hγ]
    have h6 : Summable fun c => a (homCosetEquiv h c) := (homCosetEquiv h).summable_iff.mpr ha
    rw [← ha.tsum_prod, ← (homCosetEquiv h).tsum_eq, h6.tsum_sigma]
    refine tsum_congr fun x => ?_
    haveI := hom_countable_stabilizer h (h.index x)
    let F := fun g => f (h.index x) g * (ρ ((h.rep x : G)⁻¹ * g) : ℂ)
    have h3 (k : G) : w x k = f (h.index x) (h.rep x * k) := by
      have h5 := hw (h.index x) (h.rep x) k
      rwa [hom_rep_point h x] at h5
    have h2 := integral_mul_left_eq_self (μ := dg) F (h.rep x : G)
    have h2' := lintegral_mul_left_eq_self (μ := dg) (fun g => ‖F g‖ₑ) (h.rep x : G)
    simp only [F, inv_mul_cancel_left, ← h3] at h2 h2'
    have hi : Integrable F dg := by
      refine ⟨(hm (h.index x) (h.rep x)).aestronglyMeasurable, ?_⟩
      have h5 := ENNReal.ne_top_of_tsum_ne_top (hE ▸ hfin) x
      refine lt_of_le_of_lt (le_of_eq ?_) h5.lt_top
      rw [← h2']
      exact lintegral_congr fun k => hn _ _ (h0 _)
    rw [h2, (hd (h.index x)).integral_eq_tsum' F hi]
    refine tsum_congr fun δ => integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    have h4 := hom_local_invariant h hw (h.index x) δ⁻¹ g
    simp only [F]
    rw [Subgroup.smul_def, smul_eq_mul, h4]
    simp [homCosetEquiv, mul_assoc]

end Unfold

/-! ### One orbit -/

/-- The restriction of a σ-finite measure to an orbit, as a measure on the subtype, is σ-finite. -/
theorem hom_comap_sigmaFinite {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν]
    {Ω : Set Y} (hΩ : MeasurableSet Ω) : SigmaFinite (ν.comap ((↑) : Ω → Y)) := by
  refine ⟨⟨⟨fun n => (↑) ⁻¹' spanningSets ν n, fun _ => trivial, fun n => ?_, ?_⟩⟩⟩
  · rw [comap_subtype_coe_apply hΩ]
    exact (measure_mono (image_preimage_subset _ _)).trans_lt (measure_spanningSets_lt_top ν n)
  · rw [← preimage_iUnion, iUnion_spanningSets, preimage_univ]

section Orbit

variable {G O P A Y Z W V X : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Y] [MeasurableSpace Z]

/-- The test I_z(g) = exp(−κ(λ_z(g))) φ(z·g) ψ(λ_z(g) − t) in the proof of Proposition 15.1, where
λ_z(g) = (u(z·g), a_z(g)). -/
noncomputable def homUnfoldTest (e : V ≃L[ℝ] W × Z) (κ : V →L[ℝ] ℝ) (ξ : Y → A) (u : Y → W)
    (act : O → G → Y) (chr : O → G → Z) (φ : A → ℂ) (g : V → ℝ) (t : V) (z : O) (k : G) : ℂ :=
  (Real.exp (-κ (e.symm (u (act z k), chr z k))) : ℂ) * φ (ξ (act z k)) *
    (g (e.symm (u (act z k), chr z k) - t) : ℂ)

/-- Compatibility of heights and points: 𝐡_k(z·γ) = λ_z(γk), and the adelic point of z·γ moved by k
is z·(γk). -/
structure HomHeightMatch (e : V ≃L[ℝ] W × Z) (ξ : Y → A) (u : Y → W) (act : O → G → Y)
    (chr : O → G → Z) {Γ : Subgroup G} (pt : O → Γ → P) (hk : G → P → V) (orbit : G → P → A) :
    Prop where
  height : ∀ z (γ : Γ) k, hk k (pt z γ) = e.symm (u (act z (γ * k)), chr z (γ * k))
  point : ∀ z (γ : Γ) k, orbit k (pt z γ) = ξ (act z (γ * k))

/-- The quotient disintegration of (13.5) for each orbit. `σ` is the section σ_z of the orbit map,
`d` a section of Log_z, and `dom z` a fundamental domain for G_z(F) in G(𝔸). The field `haar` is the
measure identity dg = exp(h_z(g)) τ(G_z) dν(y) dℓ dh̄ in the coordinates g = h̄ d(ℓ) σ_z(y), with h̄
in the normalized quotient [G_z]¹ and ℓ the logarithm of the stabilizer part. At the application c z
g = κ(λ_z(g)). No field mentions a test, a bump, a sum over orbits or an integral of a function. -/
structure HomUnfoldingData {act : O → G → Y} {chr : O → G → Z} {p : G → X} {Hz Q : O → Type*}
    [∀ z, Group (Hz z)] [∀ z, MeasurableSpace (Q z)] (D : HomPeriodModel act chr p Hz Q)
    (dg : Measure G) (ν : Measure Y) (da : Measure Z) (τ : O → ℝ) (c : O → G → ℝ)
    (Γz : O → Subgroup G) where
  σ : ∀ z, range (act z) → G
  d : ∀ z, Z → Hz z
  dom : O → Set G
  lift : ∀ z y, act z (σ z y) = y
  log : ∀ z a, D.L z (d z a) = Multiplicative.ofAdd a
  measurable_σ : ∀ z, Measurable (σ z)
  measurable_d : ∀ z, Measurable fun a => D.ι z (d z a)
  domain : ∀ z, IsFundamentalDomain (Γz z) (dom z) dg
  haar : ∀ z, dg.restrict (dom z) =
    (ENNReal.ofReal (τ z) • (((ν.comap ((↑) : range (act z) → Y)).prod da).prod (D.π z)).map
      fun w => D.ι z (D.s z w.2).val * (D.ι z (d z w.1.2) * σ z w.1.1)).withDensity
      fun g => ENNReal.ofReal (Real.exp (c z g))

variable {act : O → G → Y} {chr : O → G → Z} {p : G → X} {Hz Q : O → Type*}
    [∀ z, Group (Hz z)] [∀ z, MeasurableSpace (Q z)] {D : HomPeriodModel act chr p Hz Q}
    {dg : Measure G} {ν : Measure Y} {da : Measure Z} {τ : O → ℝ} {Γz : O → Subgroup G}
    {e : V ≃L[ℝ] W × Z} {κ : V →L[ℝ] ℝ} {ξ : Y → A} {u : Y → W} [MeasurableMul₂ G]
    [BorelSpace Z] [FiniteDimensional ℝ Z] [da.IsAddHaarMeasure] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace A] [TopologicalSpace A] [OpensMeasurableSpace A]

/-- Proposition 13.1 for the test I_z on one orbit, from `hom_apply_integral`. The density exp(h_z)
cancels exp(−κ(λ_z)), and the mass τ(G_z) remains once, outside the integral with the normalized
period. The logarithm ℓ is replaced by a = a_z(σ_z(y)) − ℓ. -/
theorem hom_unfold_orbit [SigmaFinite ν]
    (U : HomUnfoldingData D dg ν da τ (fun z g => κ (e.symm (u (act z g), chr z g))) Γz)
    (hact : ∀ z, Measurable (act z)) (hchr : ∀ z, Measurable (chr z))
    (hΩ : ∀ z, MeasurableSet (range (act z)))
    (hτ : ∀ z, 0 < τ z)
    (hξ : Measurable ξ) (hu : Measurable u) {φ : A → ℂ} (hφ : Continuous φ) {g : V → ℝ}
    (hg : Continuous g) (t : V) {Ψ : X → ℝ} (hΨ : Measurable fun x => Ψ (p x)) (z : O)
    (hi : IntegrableOn (fun k => homUnfoldTest e κ ξ u act chr φ g t z k * (Ψ (p k) : ℂ))
      (U.dom z) dg) :
    ∫ k in U.dom z, homUnfoldTest e κ ξ u act chr φ g t z k * (Ψ (p k) : ℂ) ∂dg =
      (τ z : ℂ) * ∫ y in range (act z), ∫ a,
        φ (ξ y) * (g (e.symm ((u y, a) - e t)) : ℂ) * D.period Ψ z y a ∂da ∂ν := by
  haveI := hom_comap_sigmaFinite (ν := ν) (hΩ z)
  haveI := D.probability z
  haveI : ProperSpace Z := FiniteDimensional.proper_real Z
  haveI : SecondCountableTopology Z := inferInstance
  have hv : Measurable fun k => ((u (act z k), chr z k) : W × Z) :=
    (hu.comp (hact z)).prodMk (hchr z)
  have hs : Measurable fun w : (range (act z) × Z) × Q z =>
      D.ι z (D.s z w.2).val * (D.ι z (U.d z w.1.2) * U.σ z w.1.1) :=
    ((D.measurable_section z).comp measurable_snd).mul
      (((U.measurable_d z).comp (measurable_snd.comp measurable_fst)).mul
        ((U.measurable_σ z).comp (measurable_fst.comp measurable_fst)))
  let b : G → range (act z) × Z := fun k => (⟨act z k, k, rfl⟩, chr z k)
  let Φ : range (act z) × Z → ℂ := fun w => φ (ξ w.1) * (g (e.symm ((u w.1, w.2) - e t)) : ℂ)
  have hb : Measurable b := ((hact z).subtype_mk).prodMk (hchr z)
  have hΦ : Measurable Φ := by
    have h2 : Continuous fun x : W × Z => (g (e.symm (x - e t)) : ℂ) :=
      Complex.continuous_ofReal.comp
        (hg.comp (e.symm.continuous.comp (continuous_id.sub continuous_const)))
    have h3 : Measurable fun w : range (act z) × Z => ((u w.1, w.2) : W × Z) :=
      (hu.comp (measurable_subtype_coe.comp measurable_fst)).prodMk measurable_snd
    exact (hφ.measurable.comp (hξ.comp (measurable_subtype_coe.comp measurable_fst))).mul
      (h2.measurable.comp h3)
  have hact' (w : (range (act z) × Z) × Q z) :
      act z (D.ι z (D.s z w.2).val * (D.ι z (U.d z w.1.2) * U.σ z w.1.1)) = w.1.1 := by
    rw [(D.fiber z _ _).mpr ⟨_, rfl⟩, (D.fiber z _ _).mpr ⟨_, rfl⟩, U.lift]
  have hchr' (w : (range (act z) × Z) × Q z) :
      chr z (D.ι z (D.s z w.2).val * (D.ι z (U.d z w.1.2) * U.σ z w.1.1)) =
        chr z (U.σ z w.1.1) - w.1.2 := by
    rw [D.shift, D.shift, U.log, show D.L z (D.s z w.2).val = 1 from (D.s z w.2).property]
    simp
  have hF (k : G) : homUnfoldTest e κ ξ u act chr φ g t z k * (Ψ (p k) : ℂ) =
      Real.exp (-κ (e.symm (u (act z k), chr z k))) • (Φ (b k) * (Ψ (p k) : ℂ)) := by
    simp only [homUnfoldTest, Φ, b, map_sub, ContinuousLinearEquiv.symm_apply_apply,
      Complex.real_smul]
    ring
  have h1 := hom_apply_integral (dg := dg.restrict (U.dom z))
    (ν.comap ((↑) : range (act z) → Y)) da (D.π z) (ENNReal.ofReal (τ z))
    (h := fun k => κ (e.symm (u (act z k), chr z k))) (b := b) (a₀ := fun y => chr z (U.σ z y))
    ((κ.continuous.comp e.symm.continuous).measurable.comp hv) hb
    ((hchr z).comp (U.measurable_σ z)) hs
    (fun y a q => Prod.ext (Subtype.ext (hact' ((y, a), q))) (hchr' ((y, a), q)))
    (U.haar z) (ENNReal.ofReal_pos.mpr (hτ z)).ne' ENNReal.ofReal_ne_top hΦ
    (Complex.measurable_ofReal.comp hΨ) (hi.congr (Eventually.of_forall hF))
  rw [integral_congr_ae (Eventually.of_forall hF)]
  refine h1.trans ?_
  rw [ENNReal.toReal_ofReal (hτ z).le, Complex.real_smul, ← integral_subtype_comap (hΩ z)
    (fun y => ∫ a, φ (ξ y) * (g (e.symm ((u y, a) - e t)) : ℂ) * D.period Ψ z y a ∂da)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => integral_congr_ae
    (Eventually.of_forall fun a => ?_))
  simp only [Φ, Function.comp_apply]
  congr 1
  rw [integral_complex_ofReal]
  congr 1
  have h2 := hom_model_period D Ψ z (D.ι z (U.d z (chr z (U.σ z y) - a)) * U.σ z y)
  rw [(D.fiber z _ _).mpr ⟨_, rfl⟩, U.lift, D.shift, U.log, toAdd_ofAdd, sub_sub_cancel] at h2
  exact h2.symm

end Orbit

/-! ### The majorant and the identity -/

section Majorant

variable {K P A V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace A]
    [TopologicalSpace A] [MeasurableSpace V] [TopologicalSpace K] [Monoid K] [MeasurableSpace K]
    {D : CountingData P A V} {κ : V →L[ℝ] ℝ} {h : K → P → V} {orbit : K → P → A}

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace A] in
/-- The rational points are countable, because the height windows are finite. -/
theorem hom_counting_countable (D : CountingData P A V) : Countable P := by
  rw [← countable_univ_iff]
  have h1 : (univ : Set P) = ⋃ n : ℕ, (D.window n : Set P) := by
    refine (eq_univ_of_forall fun x => mem_iUnion.mpr ?_).symm
    obtain ⟨n, hn⟩ := exists_nat_ge (D.height x)
    exact ⟨n, (D.mem_window n x).mpr hn⟩
  rw [h1]
  exact countable_iUnion fun n => (D.window n).countable_toSet

omit [Monoid K] in
/-- A majorant. If the summands vanish outside a finite set for all k in a compact set that carries
μ, they are bounded by a constant on this set, and the total absolute integral is at most the number
of points times the constant times the mass. -/
theorem hom_window_majorant {w : P → K → ℂ} (hw : ∀ x, Continuous (w x)) {μ : Measure K}
    {L : Set K} (hL : IsCompact L) (hs : ∀ᵐ k ∂μ, k ∈ L) {s : Finset P}
    (hz : ∀ k ∈ L, ∀ x ∉ s, w x k = 0) :
    ∃ C : ℝ, (∀ᵐ k ∂μ, ∀ x, ‖w x k‖ ≤ (s : Set P).indicator (fun _ => C) x) ∧
      ∑' x, ∫⁻ k, ‖w x k‖ₑ ∂μ ≤ s.card * (ENNReal.ofReal C * μ univ) := by
  choose B hB using fun x => hL.exists_bound_of_continuousOn (hw x).continuousOn
  let C := ∑ x ∈ s, |B x|
  have hC (x : P) (hx : x ∈ s) (k : K) (hk : k ∈ L) : ‖w x k‖ ≤ C :=
    (hB x k hk).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun x => |B x|) (fun _ _ => abs_nonneg _) hx))
  refine ⟨C, hs.mono fun k hk x => ?_, ?_⟩
  · by_cases hx : x ∈ s
    · rw [indicator_of_mem (by exact hx)]
      exact hC x hx k hk
    · rw [indicator_of_not_mem (by exact hx), hz k hk x hx, norm_zero]
  · have h0 (x : P) (hx : x ∉ s) : ∫⁻ k, ‖w x k‖ₑ ∂μ = 0 :=
      (lintegral_congr_ae (g := fun _ => 0)
        (hs.mono fun k hk => by simp [hz k hk x hx])).trans lintegral_zero
    rw [tsum_eq_sum h0]
    refine (Finset.sum_le_card_nsmul s _ (ENNReal.ofReal C * μ univ) fun x hx => ?_).trans
      (by rw [nsmul_eq_mul])
    rw [← lintegral_const]
    refine lintegral_mono_ae (hs.mono fun k hk => ?_)
    rw [← ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_le_ofReal (hC x hx k hk)

/-- The majorant for the transported sum: for a fixed center the heights and the metric ratios leave
finitely many points for all k in the support of the bump. -/
theorem hom_bump_majorant [CompactSpace A] [LocallyCompactSpace K]
    (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x)) {move : K × A → A}
    (ha : Continuous move) (hr : LocalMetricRatios h orbit) (h1 : ∀ x, h 1 x = D.multiheight x)
    (ho : ∀ k x, orbit k x = move (k, D.adelic x)) {φ : A → ℂ} {g : V → ℝ} (hφ : Continuous φ)
    (hg : Continuous g) (hc : HasCompactSupport g) {μ : Measure K} {L : Set K} (hL : IsCompact L)
    (hs : ∀ᵐ k ∂μ, k ∈ L) (t : V) :
    ∃ (s : Finset P) (C : ℝ), (∀ᵐ k ∂μ, ∀ x, ‖transportedWeight κ h orbit φ g t k x‖ ≤
        (s : Set P).indicator (fun _ => C) x) ∧
      ∑' x, ∫⁻ k, ‖transportedWeight κ h orbit φ g t k x‖ₑ ∂μ ≤
        s.card * (ENNReal.ofReal C * μ univ) := by
  obtain ⟨s, hz⟩ := exists_transport_window hh hr h1 hL φ hc t
  refine ⟨s, hom_window_majorant (w := fun x k => transportedWeight κ h orbit φ g t k x)
    (fun x => ?_) hL hs hz⟩
  have hcont := continuous_transport_of_ratios hr x
  have ho' : Continuous (fun k => orbit k x) := by
    simp only [ho]
    exact ha.comp (continuous_id.prodMk continuous_const)
  exact ((Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (κ.continuous.comp hcont).neg)).mul (hφ.comp ho')).mul
      (Complex.continuous_ofReal.comp (hg.comp (hcont.sub continuous_const)))

/-- The bound (3.1) makes ν σ-finite. -/
theorem hom_volume_sigmaFinite {Y W : Type*} [MeasurableSpace Y] [NormedAddCommGroup W]
    {ν : Measure Y} {u : Y → W} (hb : VolumeBoxBound ν u) : SigmaFinite ν := by
  refine ⟨⟨⟨fun n : ℕ => u ⁻¹' Metric.closedBall 0 n, fun _ => trivial, fun n => ?_, ?_⟩⟩⟩
  · obtain ⟨M, hM, hv⟩ := hb n
    exact (hv 0).trans_lt hM.lt_top
  · refine eq_univ_of_forall fun y => mem_iUnion.mpr ?_
    obtain ⟨n, hn⟩ := exists_nat_ge ‖u y‖
    exact ⟨n, by simpa using hn⟩

end Majorant

section Smoothed

variable {G O P A Y Z W V X : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Y] [MeasurableSpace Z]
    {act : O → G → Y} {chr : O → G → Z} {p : G → X} {Hz Q : O → Type*}
    [∀ z, Group (Hz z)] [∀ z, MeasurableSpace (Q z)] {D : HomPeriodModel act chr p Hz Q}
    {dg : Measure G} [dg.IsMulLeftInvariant] {ν : Measure Y} [SigmaFinite ν] {da : Measure Z}
    {τ : O → ℝ} {Γ : Subgroup G} [Countable Γ] {Γz : O → Subgroup G} {pt : O → Γ → P}
    {e : V ≃L[ℝ] W × Z} {κ : V →L[ℝ] ℝ} {ξ : Y → A} {u : Y → W}
    [BorelSpace Z] [FiniteDimensional ℝ Z] [da.IsAddHaarMeasure] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace A] [TopologicalSpace A] [OpensMeasurableSpace A]
    {hk : G → P → V} {orbit : G → P → A}

/-- **The unfolded identity (15.1).** The smoothed sum for the bump ϱ dg is the sum over the orbits
with the periods of Ψ_ϱ. The sum over the orbits converges absolutely. `hfin` is finiteness of the
total absolute integral of the left side. It follows from `hom_bump_majorant` in
`hom_smoothed_identity`. -/
theorem hom_smoothed_unfolding [Countable P] (h : HomRationalOrbits Γ Γz pt)
    (M : HomHeightMatch e ξ u act chr pt hk orbit)
    (U : HomUnfoldingData D dg ν da τ (fun z g => κ (e.symm (u (act z g), chr z g))) Γz)
    (hact : ∀ z, Measurable (act z)) (hchr : ∀ z, Measurable (chr z))
    (hΩ : ∀ z, MeasurableSet (range (act z)))
    (hτ : ∀ z, 0 < τ z)
    (hξ : Measurable ξ) (hu : Measurable u) {ρ : G → ℝ} (hρ : Measurable ρ) (h0 : ∀ k, 0 ≤ ρ k)
    {Ψ : X → ℝ} (hΨ : ∀ k, Ψ (p k) = ∑' γ : Γ, ρ (γ * k)) {φ : A → ℂ} (hφ : Continuous φ)
    {g : V → ℝ} (hg : Continuous g) (t : V)
    (hfin : ∑' x, ∫⁻ k, ‖transportedWeight κ hk orbit φ g t k x‖ₑ
      ∂dg.withDensity (fun k => ENNReal.ofReal (ρ k)) ≠ ∞) :
    Summable (fun z => (τ z : ℂ) * ∫ y in range (act z), ∫ a,
      φ (ξ y) * (g (e.symm ((u y, a) - e t)) : ℂ) * D.period Ψ z y a ∂da ∂ν) ∧
    ∫ k, transportedSum κ hk orbit φ g t k ∂dg.withDensity (fun k => ENNReal.ofReal (ρ k)) =
      ∑' z, (τ z : ℂ) * ∫ y in range (act z), ∫ a,
        φ (ξ y) * (g (e.symm ((u y, a) - e t)) : ℂ) * D.period Ψ z y a ∂da ∂ν := by
  haveI : ProperSpace Z := FiniteDimensional.proper_real Z
  haveI : SecondCountableTopology Z := inferInstance
  have hw (z : O) (γ : Γ) (k : G) : transportedWeight κ hk orbit φ g t k (pt z γ) =
      homUnfoldTest e κ ξ u act chr φ g t z (γ * k) := by
    simp only [transportedWeight, homUnfoldTest, M.height, M.point]
  have hf (z : O) : Measurable (homUnfoldTest e κ ξ u act chr φ g t z) := by
    have hv : Measurable fun k => ((u (act z k), chr z k) : W × Z) :=
      (hu.comp (hact z)).prodMk (hchr z)
    have h2 : Continuous fun x : W × Z => (g (e.symm x - t) : ℂ) :=
      Complex.continuous_ofReal.comp (hg.comp (e.symm.continuous.sub continuous_const))
    have h3 : Continuous fun x : W × Z => (Real.exp (-κ (e.symm x)) : ℂ) :=
      Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (κ.continuous.comp e.symm.continuous).neg)
    exact ((h3.measurable.comp hv).mul (hφ.measurable.comp (hξ.comp (hact z)))).mul
      (h2.measurable.comp hv)
  have hwm (x : P) : Measurable fun k => transportedWeight κ hk orbit φ g t k x := by
    obtain ⟨z, γ, rfl⟩ := h.cover x
    simp only [hw]
    exact (hf z).comp (measurable_const_mul _)
  have hr : Measurable fun k => ENNReal.ofReal (ρ k) := hρ.ennreal_ofReal
  have hfin' : ∑' x, ∫⁻ k, ‖transportedWeight κ hk orbit φ g t k x‖ₑ * ENNReal.ofReal (ρ k) ∂dg ≠
      ∞ := by
    refine ne_of_eq_of_ne (tsum_congr fun x => ?_) hfin
    rw [lintegral_withDensity_eq_lintegral_mul _ hr (hwm x).enorm]
    exact lintegral_congr fun k => mul_comm _ _
  obtain ⟨c1, c2, c3⟩ := hom_unfold_complex h U.domain
    (w := fun x k => transportedWeight κ hk orbit φ g t k x) hw hf hρ h0 hfin'
  have hΨm : Measurable fun k => Ψ (p k) := by
    simp only [hΨ]
    exact hom_periodize_measurable hρ h0
  simp only [← hΨ] at c1 c2 c3
  have ho (z : O) := hom_unfold_orbit U hact hchr hΩ hτ hξ hu hφ hg t hΨm z (c1 z)
  simp only [ho] at c2 c3
  refine ⟨c2, ?_⟩
  rw [← c3]
  simp only [transportedSum]
  rw [integral_tsum (fun x => (hwm x).aestronglyMeasurable) hfin]
  refine tsum_congr fun x => ?_
  rw [integral_withDensity_eq_integral_toReal_smul hr
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  simp only [ENNReal.toReal_ofReal (h0 k), Complex.real_smul]
  ring

end Smoothed

section Adelic

variable {O Y G Z A E BX PP X : Type*} [Fintype BX] [AddCommGroup BX] [MeasurableSpace A]
    [TopologicalSpace A] [CompactSpace A] [OpensMeasurableSpace A] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace (E →L[ℝ] ℝ)] [MeasurableSpace Y] [MeasurableSpace Z]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [BorelSpace Z] [FiniteDimensional ℝ Z] {r : ℕ}
    {D₀ : CountingData PP A (E →L[ℝ] ℝ)} {C : Set E} {dt : Measure (E →L[ℝ] ℝ)}
    {ω : Measure A} {evX : BX → A → ℂ} (H : AdelicData D₀ C dt ω evX Y Z r)
    [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableMul₂ G] {act : O → G → Y} {chr : O → G → Z} {p : G → X} {Hz Q : O → Type*}
    [∀ z, Group (Hz z)] [∀ z, MeasurableSpace (Q z)] {D : HomPeriodModel act chr p Hz Q}
    {dg : Measure G} [dg.IsMulLeftInvariant] {τ : O → ℝ}
    {Γ : Subgroup G} [Countable Γ] {Γz : O → Subgroup G} {pt : O → Γ → PP}
    {κ : (E →L[ℝ] ℝ) →L[ℝ] ℝ}

/-- **The hypothesis `hu` of `hom_period_comparison`**, for every bump of the family, every
continuous φ, every real ψ ∈ C_c and every center. The bumps are continuous, nonnegative and
compactly supported densities for dg. No summability or integrability is used: the family carries
condition (1) of Proposition 4.3 as a field, and the proof does not use it. -/
theorem hom_smoothed_identity (F : SmoothingFamily D₀ κ G)
    (hh : ∀ x, κ (D₀.multiheight x) = Real.log (D₀.height x)) (h : HomRationalOrbits Γ Γz pt)
    (M : HomHeightMatch H.chart H.ξ H.u act chr pt F.h F.orbit)
    (U : HomUnfoldingData D dg H.ν H.da τ
      (fun z k => κ (H.chart.symm (H.u (act z k), chr z k))) Γz)
    (hact : ∀ z, Measurable (act z)) (hchr : ∀ z, Measurable (chr z))
    (hΩ : ∀ z, MeasurableSet (range (act z))) (hτ : ∀ z, 0 < τ z)
    {ρ : Measure G → G → ℝ} (hρ : ∀ μ ∈ F.bumps, Continuous (ρ μ) ∧ HasCompactSupport (ρ μ) ∧
      (∀ k, 0 ≤ ρ μ k) ∧ μ = dg.withDensity fun k => ENNReal.ofReal (ρ μ k))
    {Ψ : Measure G → X → ℝ}
    (hΨ : ∀ μ ∈ F.bumps, ∀ k, Ψ μ (p k) = ∑' γ : Γ, ρ μ (γ * k)) :
    ∀ μ ∈ F.bumps, ∀ (φ : A → ℂ) (g : (E →L[ℝ] ℝ) → ℝ), Continuous φ → Continuous g →
      HasCompactSupport g → ∀ t, ∫ k, transportedSum κ F.h F.orbit φ g t k ∂μ =
        homPeriodSum H τ act (D.period (Ψ μ)) φ g t := by
  intro μ hμ φ g hφ hg hc t
  letI := H.haar_da
  haveI := F.probability μ hμ
  haveI := hom_volume_sigmaFinite H.bounded
  haveI : Countable PP := hom_counting_countable D₀
  obtain ⟨r1, r2, r3, r4⟩ := hρ μ hμ
  have hΨ' := hΨ μ hμ
  generalize Ψ μ = Ψ' at hΨ' ⊢
  generalize ρ μ = q at r1 r2 r3 r4 hΨ'
  subst r4
  have hs : ∀ᵐ k ∂dg.withDensity fun k => ENNReal.ofReal (q k), k ∈ tsupport q := by
    rw [ae_withDensity_iff r1.measurable.ennreal_ofReal]
    refine Eventually.of_forall fun k hk => subset_closure fun h0 => hk ?_
    simp [h0]
  obtain ⟨s, B, -, hb⟩ := hom_bump_majorant hh F.continuous_act F.ratios F.height_one F.orbit_eq
    hφ hg hc r2 hs t
  exact (hom_smoothed_unfolding h M U hact hchr hΩ hτ H.measurable_ξ H.measurable_u r1.measurable
    r3 hΨ' hφ hg t (ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))) hb)).2

/-- The estimate (4.7) in case (H) with `hu` replaced by the quotient data. The other hypotheses are
those of `hom_period_comparison`. -/
theorem hom_unfolded_comparison {S Pl BU : Type*} [Finite S] [Countable O] [Fintype BU]
    [AddCommGroup BU] {evU : BU → Y → ℂ} {j : BX →+ BU} {I : Pl → Set Y} {iso : Pl → O → Prop}
    {m : S → O → G → ℝ} {L : S → E} {c : S → Y → ℝ} (F : SmoothingFamily D₀ κ G)
    (hh : ∀ x, κ (D₀.multiheight x) = Real.log (D₀.height x)) (h : HomRationalOrbits Γ Γz pt)
    (M : HomHeightMatch H.chart H.ξ H.u act chr pt F.h F.orbit)
    (U : HomUnfoldingData D dg H.ν H.da τ
      (fun z k => κ (H.chart.symm (H.u (act z k), chr z k))) Γz)
    (hact : ∀ z, Measurable (act z)) (hchr : ∀ z, Measurable (chr z)) (hτ : ∀ z, 0 < τ z)
    {ρ : Measure G → G → ℝ} (hρ : ∀ μ ∈ F.bumps, Continuous (ρ μ) ∧ HasCompactSupport (ρ μ) ∧
      (∀ k, 0 ≤ ρ μ k) ∧ μ = dg.withDensity fun k => ENNReal.ofReal (ρ μ k))
    {Ψ : Measure G → X → ℝ}
    (hΨ : ∀ μ ∈ F.bumps, ∀ k, Ψ μ (p k) = ∑' γ : Γ, ρ μ (γ * k))
    (hi : HomPeriodInputs H.ν H.u act chr I iso m (fun V => homClassPairing H (L V)) c)
    (hL : ∀ V, L V ∈ C ∧ L V ≠ 0) (hb : HomBrauerBridge evU evX H.ξ j) (hx : H.index = 1)
    (hr : HomRamifiedLimit evU j H.ν H.ξ H.u)
    (horb : ∀ y, HasSum (fun z => (range (act z)).indicator (fun _ => (τ z : ℂ)) y)
      (∑ b, evU b y))
    {mean : Measure G → ℝ}
    (hl : ∀ μ ∈ F.bumps, HomPeriodLimit act chr iso m (D.period (Ψ μ)) (mean μ))
    (hm : ∀ μ ∈ F.bumps, mean μ = 1)
    (hP : ∀ μ ∈ F.bumps, ∀ z, Measurable (Function.uncurry (D.period (Ψ μ) z)))
    (hM : ∀ μ ∈ F.bumps, ∃ B, ∀ z k, |D.period (Ψ μ) z (act z k) (chr z k)| ≤ B) :
    BumpError F (deepFilter C) id (comparisonMean H) :=
  hom_period_comparison H F hi hL hb hx hr (fun z => (hτ z).le) horb hl hm hP hM
    (hom_smoothed_identity H F hh h M U hact hchr hi.orbit hτ hρ hΨ)

end Adelic

/-! ### A model

G = ℝ³ with coordinates (y, a, v), rational group ℤ × 0 × ℤ and rational points ℤ. The stabilizer is
the plane of (a, v), its character coordinate is a, and its rational points 0 × 0 × ℤ have quotient
ℝ/ℤ in the kernel. The mass is 2 and the anticanonical exponent is y. -/

section Example

/-- The group ℝ³, written multiplicatively. -/
def HomModelGroup : Type := Multiplicative (ℝ × ℝ × ℝ)

noncomputable instance : CommGroup HomModelGroup :=
  inferInstanceAs (CommGroup (Multiplicative (ℝ × ℝ × ℝ)))

noncomputable instance : TopologicalSpace HomModelGroup :=
  inferInstanceAs (TopologicalSpace (ℝ × ℝ × ℝ))

noncomputable instance : MeasurableSpace HomModelGroup :=
  inferInstanceAs (MeasurableSpace (ℝ × ℝ × ℝ))

instance homModelBorelSpace : BorelSpace HomModelGroup := inferInstanceAs (BorelSpace (ℝ × ℝ × ℝ))

/-- The element with given coordinates. -/
def homModelPoint (x : ℝ × ℝ × ℝ) : HomModelGroup := Multiplicative.ofAdd x

/-- The coordinates (y, a, v) of an element. -/
def homModelCoord (g : HomModelGroup) : ℝ × ℝ × ℝ := Multiplicative.toAdd g

/-- Coordinates of a product. -/
theorem hom_model_coord_mul (g k : HomModelGroup) :
    homModelCoord (g * k) = homModelCoord g + homModelCoord k := rfl

/-- Coordinates of an inverse. -/
theorem hom_model_coord_inv (g : HomModelGroup) : homModelCoord g⁻¹ = -homModelCoord g := rfl

/-- Coordinates of the identity. -/
theorem hom_model_coord_one : homModelCoord 1 = 0 := rfl

/-- Coordinates of a point given by coordinates. -/
theorem hom_model_coord_point (x : ℝ × ℝ × ℝ) : homModelCoord (homModelPoint x) = x := rfl

/-- The coordinates determine the element. -/
theorem hom_model_coord_injective : Function.Injective homModelCoord := fun _ _ h => h

/-- The coordinates are measurable. -/
theorem hom_model_coord_measurable : Measurable homModelCoord := measurable_id

/-- The coordinates are continuous. -/
theorem hom_model_coord_continuous : Continuous homModelCoord := continuous_id

instance homModelMeasurableMul : MeasurableMul₂ HomModelGroup :=
  ⟨(measurable_add : Measurable fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => p.1 + p.2)⟩

/-- Lebesgue measure. -/
noncomputable def homModelHaar : Measure HomModelGroup := (volume : Measure (ℝ × ℝ × ℝ))

instance homModelHaarInvariant : homModelHaar.IsMulLeftInvariant := by
  haveI : (volume : Measure (ℝ × ℝ × ℝ)).IsAddLeftInvariant :=
    inferInstanceAs ((volume : Measure ℝ).prod
      ((volume : Measure ℝ).prod (volume : Measure ℝ))).IsAddLeftInvariant
  exact ⟨fun g => map_add_left_eq_self (volume : Measure (ℝ × ℝ × ℝ)) (homModelCoord g)⟩

/-- The rational group ℤ × 0 × ℤ. -/
noncomputable def homModelRational : Subgroup HomModelGroup where
  carrier := {g | (∃ m : ℤ, (m : ℝ) = (homModelCoord g).1) ∧ (homModelCoord g).2.1 = 0 ∧
    ∃ n : ℤ, (n : ℝ) = (homModelCoord g).2.2}
  one_mem' := ⟨⟨0, by simp [hom_model_coord_one]⟩, rfl, ⟨0, by simp [hom_model_coord_one]⟩⟩
  mul_mem' := by
    rintro g k ⟨⟨m, hm⟩, h0, n, hn⟩ ⟨⟨m', hm'⟩, h0', n', hn'⟩
    refine ⟨⟨m + m', ?_⟩, ?_, n + n', ?_⟩ <;>
      simp [hom_model_coord_mul, hm, hm', h0, h0', hn, hn']
  inv_mem' := by
    rintro g ⟨⟨m, hm⟩, h0, n, hn⟩
    refine ⟨⟨-m, ?_⟩, ?_, -n, ?_⟩ <;> simp [hom_model_coord_inv, hm, h0, hn]

/-- The rational stabilizer 0 × 0 × ℤ. -/
noncomputable def homModelStabilizer : Subgroup HomModelGroup where
  carrier := {g | (homModelCoord g).1 = 0 ∧ (homModelCoord g).2.1 = 0 ∧
    ∃ n : ℤ, (n : ℝ) = (homModelCoord g).2.2}
  one_mem' := ⟨rfl, rfl, ⟨0, by simp [hom_model_coord_one]⟩⟩
  mul_mem' := by
    rintro g k ⟨hm, h0, n, hn⟩ ⟨hm', h0', n', hn'⟩
    refine ⟨?_, ?_, n + n', ?_⟩ <;> simp [hom_model_coord_mul, hm, hm', h0, h0', hn, hn']
  inv_mem' := by
    rintro g ⟨hm, h0, n, hn⟩
    refine ⟨?_, ?_, -n, ?_⟩ <;> simp [hom_model_coord_inv, hm, h0, hn]

instance homModelRationalCountable : Countable homModelRational := by
  refine Function.Injective.countable (f := fun g : homModelRational =>
    (⌊(homModelCoord g).1⌋, ⌊(homModelCoord g).2.2⌋)) ?_
  rintro ⟨g, ⟨m, hm⟩, h0, n, hn⟩ ⟨g', ⟨m', hm'⟩, h0', n', hn'⟩ he
  simp only [← hm, ← hm', ← hn, ← hn', Int.floor_intCast, Prod.mk.injEq] at he
  refine Subtype.ext (hom_model_coord_injective (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · rw [← hm, ← hm', he.1]
  · rw [h0, h0']
  · rw [← hn, ← hn', he.2]

/-- The orbit map: the first coordinate. -/
def homModelAct (_ : Unit) (g : HomModelGroup) : ℝ := (homModelCoord g).1

/-- The character coordinate: the second coordinate. -/
def homModelChar (_ : Unit) (g : HomModelGroup) : ℝ := (homModelCoord g).2.1

/-- The rational points are the integers, and γ = (m, 0, n) moves 0 to m. -/
noncomputable def homModelOrbit (_ : Unit) (γ : homModelRational) : ℤ := ⌊(homModelCoord γ).1⌋

/-- The rational point of γ is its first coordinate. -/
theorem hom_model_orbit_cast (z : Unit) (γ : homModelRational) :
    (homModelOrbit z γ : ℝ) = (homModelCoord γ).1 := by
  obtain ⟨⟨m, hm⟩, -⟩ := γ.property
  rw [homModelOrbit, ← hm, Int.floor_intCast]

/-- One rational orbit, with infinite rational stabilizer. -/
theorem hom_model_orbits :
    HomRationalOrbits homModelRational (fun _ : Unit => homModelStabilizer) homModelOrbit where
  le _ := by
    rintro g ⟨hm, h0, hn⟩
    exact ⟨⟨0, by simp [hm]⟩, h0, hn⟩
  cover n := ⟨(), ⟨homModelPoint (n, 0, 0), ⟨n, rfl⟩, rfl, 0, by simp [hom_model_coord_point]⟩, by
    simp [homModelOrbit, hom_model_coord_point]⟩
  fiber z z' γ γ' := by
    rw [← Int.cast_inj (α := ℝ), hom_model_orbit_cast, hom_model_orbit_cast]
    obtain ⟨-, h0, n, hn⟩ := γ.property
    obtain ⟨-, h0', n', hn'⟩ := γ'.property
    constructor
    · intro he
      refine ⟨rfl, ?_, ?_, n' - n, ?_⟩ <;>
        simp [hom_model_coord_mul, hom_model_coord_inv, he, h0, h0', ← hn, ← hn', sub_eq_add_neg]
    · rintro ⟨-, he, -⟩
      have h1 : (homModelCoord γ').1 + -(homModelCoord γ).1 = 0 := he
      linarith

/-- The section of ℝ → ℝ/ℤ with values in (0, 1] carries the circle measure to Lebesgue measure. -/
theorem hom_model_sec_preserving :
    MeasurePreserving (fun x : UnitAddCircle => (AddCircle.equivIoc (1 : ℝ) 0 x : ℝ)) volume
      (volume.restrict (Ioc 0 1)) := by
  have hm : Measurable fun x : UnitAddCircle => (AddCircle.equivIoc (1 : ℝ) 0 x : ℝ) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable
  have h1 := UnitAddCircle.measurePreserving_mk 0
  rw [zero_add] at h1
  refine ⟨hm, ?_⟩
  rw [← h1.map_eq, Measure.map_map hm h1.measurable]
  refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact congrArg Subtype.val
    ((AddCircle.equivIoc (1 : ℝ) 0).apply_symm_apply ⟨x, by simpa using hx⟩)

/-- The period data: the stabilizer is the plane of (a, v), its logarithm is −a, and the kernel
quotient is the circle ℝ/ℤ in v. -/
noncomputable def homUnfoldModel :
    HomPeriodModel homModelAct homModelChar
      (Quotient.mk (QuotientGroup.rightRel homModelRational))
      (fun _ : Unit => Multiplicative (ℝ × ℝ)) (fun _ => UnitAddCircle) where
  ι _ := { toFun := fun h => homModelPoint (0, h.toAdd), map_one' := rfl
           map_mul' := fun h k => hom_model_coord_injective (by
            simp [hom_model_coord_mul, hom_model_coord_point]) }
  L _ := { toFun := fun h => Multiplicative.ofAdd (-h.toAdd.1), map_one' := by simp
           map_mul' := fun h k => by simp [neg_add, add_comm] }
  q _ k := (k.val.toAdd.2 : UnitAddCircle)
  s _ x := ⟨Multiplicative.ofAdd (0, (AddCircle.equivIoc (1 : ℝ) 0 x : ℝ)), by
    simp [MonoidHom.mem_ker]⟩
  T _ k := MeasurableEquiv.addRight (k.val.toAdd.2 : UnitAddCircle)
  π _ := volume
  fiber _ g g' := by
    constructor
    · intro he
      refine ⟨Multiplicative.ofAdd ((homModelCoord g').2 - (homModelCoord g).2),
        hom_model_coord_injective (Prod.ext ?_ ?_)⟩
      · have h1 : (homModelCoord g').1 = (homModelCoord g).1 := he
        simp [hom_model_coord_mul, hom_model_coord_point, h1]
      · simp [hom_model_coord_mul, hom_model_coord_point]
    · rintro ⟨k, rfl⟩
      simp [homModelAct, hom_model_coord_mul, hom_model_coord_point]
  shift _ k g := by
    simp [homModelChar, hom_model_coord_mul, hom_model_coord_point, add_comm]
  right_inverse _ x := (AddCircle.equivIoc (1 : ℝ) 0).symm_apply_apply x
  translate _ k k' := by simp
  probability _ := ⟨by simp⟩
  invariant _ k := measurePreserving_add_right volume (k.val.toAdd.2 : UnitAddCircle)
  measurable_section _ := by
    have h1 : Measurable fun x : UnitAddCircle =>
        ((0, 0, (AddCircle.equivIoc (1 : ℝ) 0 x : ℝ)) : ℝ × ℝ × ℝ) :=
      measurable_const.prodMk (measurable_const.prodMk hom_model_sec_preserving.measurable)
    exact h1
  descend _ k k' he g := by
    refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
    have h1 : k.val.toAdd.1 = 0 := neg_eq_zero.mp (MonoidHom.mem_ker.mp k.property)
    have h2 : k'.val.toAdd.1 = 0 := neg_eq_zero.mp (MonoidHom.mem_ker.mp k'.property)
    have h3 : ((k'.val.toAdd.2 - k.val.toAdd.2 : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, ← he, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h3
    refine ⟨⟨0, ?_⟩, ?_, n, ?_⟩
    · simp [hom_model_coord_mul, hom_model_coord_inv, hom_model_coord_point]
    · simp [hom_model_coord_mul, hom_model_coord_inv, hom_model_coord_point, h1, h2]
    · rw [zsmul_one] at hn
      rw [hn]
      simp [hom_model_coord_mul, hom_model_coord_inv, hom_model_coord_point]
      ring

/-- The orbit measure exp(−y)/2 dy. -/
noncomputable def homModelBase : Measure ℝ :=
  (volume : Measure ℝ).withDensity fun y => ENNReal.ofReal (Real.exp (-y) / 2)

instance homModelBaseSigmaFinite : SigmaFinite homModelBase := SigmaFinite.withDensity_ofReal _

/-- The adelic orbit is the whole line. -/
theorem hom_model_act_range (z : Unit) : range (homModelAct z) = univ :=
  eq_univ_of_forall fun y => ⟨homModelPoint (y, 0, 0), rfl⟩

/-- The set 0 < v ≤ 1 is a fundamental domain for the rational stabilizer. -/
theorem hom_model_domain : IsFundamentalDomain homModelStabilizer
    {g : HomModelGroup | (homModelCoord g).2.2 ∈ Ioc (0 : ℝ) 1} homModelHaar := by
  refine IsFundamentalDomain.mk' ?_ fun x => ?_
  · exact (measurable_snd.comp (measurable_snd.comp hom_model_coord_measurable)
      measurableSet_Ioc).nullMeasurableSet
  obtain ⟨n, hn, hu⟩ := existsUnique_add_zsmul_mem_Ioc (one_pos : (0 : ℝ) < 1)
    (homModelCoord x).2.2 0
  refine ⟨⟨homModelPoint (0, 0, n), rfl, rfl, n, rfl⟩, ?_, ?_⟩
  · simpa [Subgroup.smul_def, hom_model_coord_mul, hom_model_coord_point, add_comm] using hn
  · rintro ⟨g, hg, h0, m, hm⟩ hd
    have h1 := hu m (by
      simpa [Subgroup.smul_def, hom_model_coord_mul, ← hm, add_comm] using hd)
    refine Subtype.ext (hom_model_coord_injective (Prod.ext hg (Prod.ext h0 ?_)))
    rw [← hm, h1]
    rfl

/-- The product measure in the coordinates of the disintegration. -/
theorem hom_model_map :
    (((homModelBase.comap ((↑) : range (homModelAct ()) → ℝ)).prod volume).prod
      (volume : Measure UnitAddCircle)).map (fun w => homModelPoint
        (w.1.1, -w.1.2, (AddCircle.equivIoc (1 : ℝ) 0 w.2 : ℝ))) =
      (homModelBase.prod ((volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Ioc 0 1))) :
        Measure (ℝ × ℝ × ℝ)) := by
  have hr : MeasurableSet (range (homModelAct ())) := by
    rw [hom_model_act_range]; exact MeasurableSet.univ
  haveI := hom_comap_sigmaFinite (ν := homModelBase) hr
  have h1 : MeasurePreserving ((↑) : range (homModelAct ()) → ℝ)
      (homModelBase.comap ((↑) : range (homModelAct ()) → ℝ)) homModelBase :=
    ⟨measurable_subtype_coe, by
      rw [map_comap_subtype_coe hr, hom_model_act_range, Measure.restrict_univ]⟩
  have h2 := (h1.prod (Measure.measurePreserving_neg (volume : Measure ℝ))).prod
    hom_model_sec_preserving
  exact ((measurePreserving_prodAssoc homModelBase (volume : Measure ℝ)
    ((volume : Measure ℝ).restrict (Ioc 0 1))).comp h2).map_eq

/-- The disintegration: mass 2, density exp(y), and orbit measure exp(−y)/2 dy. -/
theorem hom_model_haar :
    homModelHaar.restrict {g : HomModelGroup | (homModelCoord g).2.2 ∈ Ioc (0 : ℝ) 1} =
      (ENNReal.ofReal 2 • (homModelBase.prod ((volume : Measure ℝ).prod
        ((volume : Measure ℝ).restrict (Ioc 0 1))) : Measure (ℝ × ℝ × ℝ))).withDensity
        fun x => ENNReal.ofReal (Real.exp x.1) := by
  have h1 : {g : HomModelGroup | (homModelCoord g).2.2 ∈ Ioc (0 : ℝ) 1} =
      ((univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ Ioc (0 : ℝ) 1) : Set (ℝ × ℝ × ℝ)) := by
    ext x
    exact ⟨fun h => ⟨trivial, trivial, h⟩, fun h => h.2.2⟩
  have h2 : homModelHaar.restrict {g : HomModelGroup | (homModelCoord g).2.2 ∈ Ioc (0 : ℝ) 1} =
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod
        ((volume : Measure ℝ).restrict (Ioc 0 1))) : Measure (ℝ × ℝ × ℝ)) := by
    rw [h1]
    change ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))).restrict
      _ = _
    rw [← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ]
  have m1 : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (-y) / 2) := by fun_prop
  have m2 : Measurable fun x : ℝ × ℝ × ℝ => ENNReal.ofReal (Real.exp x.1) := by fun_prop
  have m3 : Measurable fun x : ℝ × ℝ × ℝ => ENNReal.ofReal (Real.exp (-x.1) / 2) := by fun_prop
  have m4 : Measurable ((fun x : ℝ × ℝ × ℝ => ENNReal.ofReal (Real.exp (-x.1) / 2)) *
      fun x => ENNReal.ofReal (Real.exp x.1)) := m3.mul m2
  rw [h2, homModelBase, prod_withDensity_left m1, withDensity_smul_measure,
    ← withDensity_mul _ m3 m2, ← withDensity_smul _ m4]
  have h3 : (ENNReal.ofReal 2 • ((fun x : ℝ × ℝ × ℝ => ENNReal.ofReal (Real.exp (-x.1) / 2)) *
      fun x => ENNReal.ofReal (Real.exp x.1))) = 1 := by
    funext x
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Pi.one_apply]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
      Real.exp_neg]
    have h4 := (Real.exp_pos x.1).ne'
    rw [show 2 * ((Real.exp x.1)⁻¹ / 2 * Real.exp x.1) = 1 by field_simp; ring, ENNReal.ofReal_one]
  rw [h3, withDensity_one]

/-- The quotient data of the model. -/
noncomputable def homModelUnfolding :
    HomUnfoldingData homUnfoldModel homModelHaar homModelBase (volume : Measure ℝ)
      (fun _ => 2) (fun z g => ContinuousLinearMap.fst ℝ ℝ ℝ
        ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).symm (homModelAct z g, homModelChar z g)))
      (fun _ => homModelStabilizer) where
  σ _ y := homModelPoint (y, 0, 0)
  d _ a := Multiplicative.ofAdd (-a, 0)
  dom _ := {g | (homModelCoord g).2.2 ∈ Ioc (0 : ℝ) 1}
  lift _ _ := rfl
  log _ a := by simp [homUnfoldModel]
  measurable_σ _ := by
    have h1 : Measurable fun y : range (homModelAct ()) => (((y : ℝ), 0, 0) : ℝ × ℝ × ℝ) := by
      fun_prop
    exact h1
  measurable_d _ := by
    have h1 : Measurable fun a : ℝ => ((0, -a, 0) : ℝ × ℝ × ℝ) := by fun_prop
    exact h1
  domain _ := hom_model_domain
  haar _ := by
    have h1 : (fun w : (range (homModelAct ()) × ℝ) × UnitAddCircle =>
        homUnfoldModel.ι () (homUnfoldModel.s () w.2).val *
          (homUnfoldModel.ι () (Multiplicative.ofAdd (-w.1.2, 0)) *
            homModelPoint ((w.1.1 : ℝ), 0, 0))) =
        fun w => homModelPoint (w.1.1, -w.1.2, (AddCircle.equivIoc (1 : ℝ) 0 w.2 : ℝ)) := by
      funext w
      refine hom_model_coord_injective ?_
      simp [homUnfoldModel, hom_model_coord_mul, hom_model_coord_point]
    refine hom_model_haar.trans ?_
    rw [← hom_model_map, ← h1]
    rfl

/-- The unfolded identity in the model, with every hypothesis discharged. The rational points are ℤ,
the stabilizer mass is 2, the anticanonical exponent is y, and the period is an integral over (0,
1]. -/
theorem hom_model_unfolding {ρ : HomModelGroup → ℝ} (hρ : Continuous ρ)
    (hc : HasCompactSupport ρ) (h0 : ∀ k, 0 ≤ ρ k) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {g : ℝ × ℝ → ℝ} (hg : Continuous g) (hg' : HasCompactSupport g) (t : ℝ × ℝ) :
    ∫ k, (∑' n : ℤ, (Real.exp (-(n + (homModelCoord k).1)) : ℂ) * φ (n + (homModelCoord k).1) *
        (g ((n + (homModelCoord k).1, (homModelCoord k).2.1) - t) : ℂ))
        ∂homModelHaar.withDensity (fun k => ENNReal.ofReal (ρ k)) =
      2 * ∫ y, ∫ a, φ y * (g ((y, a) - t) : ℂ) *
        ((∫ v in Ioc (0 : ℝ) 1, ∑' γ : homModelRational, ρ (γ * homModelPoint (y, a, v)) : ℝ) : ℂ)
          ∂(volume : Measure ℝ) ∂homModelBase := by
  let hk : HomModelGroup → ℤ → ℝ × ℝ := fun k n => (n + (homModelCoord k).1, (homModelCoord k).2.1)
  let orbit : HomModelGroup → ℤ → ℝ := fun k n => n + (homModelCoord k).1
  let κ := ContinuousLinearMap.fst ℝ ℝ ℝ
  have M : HomHeightMatch (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) (id : ℝ → ℝ) (id : ℝ → ℝ)
      homModelAct homModelChar homModelOrbit hk orbit := by
    constructor
    · intro z γ k
      refine Prod.ext ?_ ?_
      · simp [hk, hom_model_orbit_cast, homModelAct, hom_model_coord_mul]
      · simp [hk, homModelChar, hom_model_coord_mul, γ.property.2.1]
    · intro z γ k
      simp [orbit, hom_model_orbit_cast, homModelAct, hom_model_coord_mul]
  let Ψ : Quotient (QuotientGroup.rightRel homModelRational) → ℝ :=
    homPeriodize homModelRational ρ
  have hΨ (k : HomModelGroup) : Ψ (Quotient.mk _ k) = ∑' γ : homModelRational, ρ (γ * k) := rfl
  haveI : IsFiniteMeasureOnCompacts homModelHaar :=
    inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure (ℝ × ℝ × ℝ)))
  have hfin : ∑' n, ∫⁻ k, ‖transportedWeight κ hk orbit φ g t k n‖ₑ
      ∂homModelHaar.withDensity (fun k => ENNReal.ofReal (ρ k)) ≠ ∞ := by
    haveI : IsFiniteMeasure (homModelHaar.withDensity fun k => ENNReal.ofReal (ρ k)) :=
      isFiniteMeasure_withDensity_ofReal
        (hρ.integrable_of_hasCompactSupport hc).hasFiniteIntegral
    obtain ⟨R, hR⟩ := (show IsCompact (tsupport ρ) from hc).exists_bound_of_continuousOn
      (continuous_fst.comp hom_model_coord_continuous).continuousOn
    obtain ⟨B, hB⟩ := (show IsCompact (tsupport g) from hg').exists_bound_of_continuousOn
      continuous_fst.continuousOn
    have hs : ∀ᵐ k ∂homModelHaar.withDensity fun k => ENNReal.ofReal (ρ k), k ∈ tsupport ρ := by
      rw [ae_withDensity_iff hρ.measurable.ennreal_ofReal]
      exact Eventually.of_forall fun k hk => subset_closure fun h0 => hk (by simp [h0])
    obtain ⟨C, -, hC⟩ := hom_window_majorant
      (w := fun (n : ℤ) k => transportedWeight κ hk orbit φ g t k n)
      (fun n => by
        have h1 : Continuous fun k => (n : ℝ) + (homModelCoord k).1 :=
          continuous_const.add (continuous_fst.comp hom_model_coord_continuous)
        have h2 : Continuous fun k => hk k n :=
          h1.prodMk (continuous_fst.comp (continuous_snd.comp hom_model_coord_continuous))
        exact ((Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (κ.continuous.comp h2).neg)).mul (hφ.comp h1)).mul
            (Complex.continuous_ofReal.comp (hg.comp (h2.sub continuous_const))))
      hc hs (s := Finset.Icc ⌈t.1 - R - B⌉ ⌊t.1 + R + B⌋) (fun k hk' n hn => by
        have h1 : g (hk k n - t) = 0 := by
          by_contra hne
          have h2 := abs_le.mp (hB _ (subset_closure hne))
          have h3 := abs_le.mp (hR k hk')
          simp only [hk, Prod.fst_sub, Function.comp_apply] at h2 h3
          refine hn (Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩) <;> linarith
        simp [transportedWeight, h1])
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))) hC
  have hΩ (z : Unit) : MeasurableSet (range (homModelAct z)) := by
    rw [hom_model_act_range]; exact MeasurableSet.univ
  have h1 := (hom_smoothed_unfolding hom_model_orbits M homModelUnfolding
    (fun _ => measurable_fst.comp hom_model_coord_measurable)
    (fun _ => measurable_fst.comp (measurable_snd.comp hom_model_coord_measurable)) hΩ
    (fun _ => two_pos) measurable_id measurable_id hρ.measurable h0 hΨ hφ hg t hfin).2
  have hP (y a : ℝ) : homUnfoldModel.period Ψ () y a =
      ∫ v in Ioc (0 : ℝ) 1, ∑' γ : homModelRational, ρ (γ * homModelPoint (y, a, v)) := by
    have h2 := hom_model_period homUnfoldModel Ψ () (homModelPoint (y, a, 0))
    have h3 : Measurable fun v : ℝ => ∑' γ : homModelRational, ρ (γ * homModelPoint (y, a, v)) := by
      have h4 : Measurable fun v : ℝ => ((y, a, v) : ℝ × ℝ × ℝ) := by fun_prop
      exact (hom_periodize_measurable hρ.measurable h0).comp h4
    rw [← hom_model_sec_preserving.map_eq, integral_map
      hom_model_sec_preserving.measurable.aemeasurable h3.aestronglyMeasurable]
    refine h2.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
    simp only [hΨ]
    refine tsum_congr fun γ => congrArg (fun k => ρ (γ * k)) (hom_model_coord_injective ?_)
    simp [homUnfoldModel, hom_model_coord_mul, hom_model_coord_point]
  rw [tsum_fintype, Fintype.sum_unique] at h1
  refine h1.trans (congrArg₂ (· * ·) (by norm_num) ?_)
  rw [hom_model_act_range, Measure.restrict_univ]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  beta_reduce
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  exact congrArg (fun x : ℝ => φ y * (g ((y, a) - t) : ℂ) * (x : ℂ)) (hP y a)

end Example

end Manin
