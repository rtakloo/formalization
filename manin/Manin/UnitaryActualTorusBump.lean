import Manin.UnitaryActualTorusFourier
import Manin.SmallBumps
import Manin.UnfoldDensity
import Mathlib.RingTheory.RootsOfUnity.Basic

/-! §8, v1 lines 2715–2728. A normalized adelic bump periodizes to a
compactly supported quotient test with every selected coefficient equal
to one. The counting chart fixes the measure on the quotient. The
unfolding identities here concern only the torus variable. -/

namespace Manin

open Additive Multiplicative MeasureTheory Filter Set Topology

variable {A G : Type*} [CommGroup A] [CommGroup G] [TopologicalSpace A]
    [IsTopologicalGroup A] [MeasurableSpace A] [BorelSpace A]
    [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G]
    (d : G →* A) [DiscreteTopology d.range]
    (hΓ : IsClosed (d.range : Set A)) {ω : Measure A} {b : A → ℝ}

section Counting

variable [T2Space A] [LocallyCompactSpace A] [BorelSpace (A ⧸ d.range)]
    (e : G × (A ⧸ d.range) ≃ᵐ A) {μ : Measure (A ⧸ d.range)} [SigmaFinite μ]
    (hμ : UnitaryTorusCounting d e ω μ)

include hμ in
omit [TopologicalSpace A] [IsTopologicalGroup A] [BorelSpace A] [MeasurableSingletonClass G]
  [Countable G] [DiscreteTopology d.range] [T2Space A] [LocallyCompactSpace A]
  [BorelSpace (A ⧸ d.range)] [SigmaFinite μ] in
/-- The chart uses each rational point exactly once. -/
theorem unitary_torus_counting_injective : Function.Injective d := by
  intro g g' he
  exact congrArg Prod.fst (e.injective (show e (g, 1) = e (g', 1) by
    rw [hμ.1 g, hμ.1 g', he]))

include hΓ hμ in
omit [BorelSpace A] [T2Space A] [BorelSpace (A ⧸ d.range)] in
/-- Descend the periodization and integrate it using the counting chart. -/
theorem unitary_torus_periodize (hb : Continuous b) (hc : HasCompactSupport b)
    (hi : Integrable b ω) :
    ∃ B : (A ⧸ d.range) → ℝ, Continuous B ∧ HasCompactSupport B ∧
      (∀ a, B (QuotientGroup.mk a) = periodize d.range b a) ∧
      tsupport B ⊆ QuotientGroup.mk '' tsupport b ∧
      (∫ q, B q ∂μ) = ∫ a, b a ∂ω := by
  letI : IsClosed (d.range : Set A) := hΓ
  let B := fun q ↦ periodize d.range b (e (1, q))
  have he (a : A) : B (QuotientGroup.mk a) = periodize d.range b a := by
    let x := e (1, QuotientGroup.mk a)
    have hx : (x : A ⧸ d.range) = a := hμ.2.1 _
    have hm : x / a ∈ d.range := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_div, hx, div_self']
    exact (congrArg (periodize d.range b) (div_mul_cancel x a).symm).trans
      (periodize_mul_left d.range b ⟨x / a, hm⟩ a)
  have hB : Continuous B := by
    apply (QuotientGroup.isQuotientMap_mk d.range).continuous_iff.mpr
    exact (continuous_periodize hΓ hb hc).congr fun a ↦ (he a).symm
  have hk := hc.image (QuotientGroup.continuous_mk (N := d.range))
  have hs : tsupport B ⊆ QuotientGroup.mk '' tsupport b := by
    refine closure_minimal ?_ hk.isClosed
    intro q hq
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    have hp : periodize d.range b a ≠ 0 := (he a).symm.trans_ne hq
    obtain ⟨γ, hγ⟩ : ∃ γ : d.range, b (γ.val * a) ≠ 0 := by
      by_contra hz
      push_neg at hz
      exact hp (by simp [periodize, hz])
    refine ⟨γ.val * a, subset_closure hγ, ?_⟩
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr γ.property, one_mul]
  refine ⟨B, hB, hk.of_isClosed_subset (isClosed_tsupport B) hs, he, hs, ?_⟩
  have hw : (Measure.count.prod μ).map e = ω := by
    rw [← hμ.2.2, Measure.map_map e.measurable e.symm.measurable]
    simp
  have ht : Integrable (fun p ↦ b (e p)) (Measure.count.prod μ) :=
    (integrable_map_equiv e b).mp (hw.symm ▸ hi)
  rw [← hw, integral_map_equiv, integral_prod_symm _ ht]
  apply integral_congr_ae
  filter_upwards [ht.prod_left_ae] with q hq
  rw [integral_countable' hq]
  simp only [count_real_singleton, one_smul, Function.comp_apply]
  have hx (g : G) : b (e (g, q)) = b (d g * e (1, q)) := congrArg b (hμ.1 g q)
  simp only [hx]
  exact ((MonoidHom.ofInjective (unitary_torus_counting_injective d e hμ)).toEquiv.tsum_eq
    (fun γ : d.range ↦ b (γ.val * e (1, q)))).symm

end Counting

section Characters

variable {Q J R : Type*} [CommGroup Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CommGroup R] [TopologicalSpace R] (L : Q →ₜ* Multiplicative (J → ℝ))
    (s : Multiplicative (J → ℝ) →ₜ* Q) (hs : ∀ u, L (s u) = u)
    (f : R →ₜ* Q) [Finite (unitaryTorusSelected L s hs f)]

omit [IsTopologicalGroup Q] in
private theorem eventually_trivial_aux (χ : Q →ₜ* Circle) (n : ℕ) (hn : 0 < n)
    (hχ : χ ^ n = 1) : ∀ᶠ x in 𝓝 (1 : Q), χ x = 1 := by
  letI : NeZero n := ⟨hn.ne'⟩
  let z := fun x ↦ rootsOfUnity.mkOfPowEq (χ x : ℂ) (n := n) (by
    have h : χ x ^ n = 1 := by
      let ev : (Q →ₜ* Circle) →* Circle :=
        ⟨⟨fun ψ ↦ ψ x, rfl⟩, fun _ _ ↦ rfl⟩
      rw [← show ev χ = χ x from rfl, ← map_pow, hχ, map_one]
    exact (map_pow Circle.coeHom _ _).symm.trans (congrArg Circle.coeHom h))
  have hz : (range fun x ↦ (χ x : ℂ)).Finite :=
    (finite_range (fun y : rootsOfUnity n ℂ ↦ (y.val : ℂ))).subset (by
      rintro _ ⟨x, rfl⟩
      exact ⟨z x, rfl⟩)
  have hn' : (range (fun x ↦ (χ x : ℂ)) \ {1})ᶜ ∈ 𝓝 (1 : ℂ) :=
    (hz.diff.isClosed.isOpen_compl).mem_nhds (by simp)
  have ht : Continuous (fun x ↦ (χ x : ℂ)) :=
    continuous_subtype_val.comp (map_continuous χ)
  have hmem : (range (fun x ↦ (χ x : ℂ)) \ {1})ᶜ ∈ 𝓝 (χ 1 : ℂ) := by
    simpa only [map_one, Circle.coe_one] using hn'
  filter_upwards [ht.tendsto 1 hmem] with x hx
  by_contra he
  exact hx ⟨mem_range_self x, fun h ↦ he (Circle.coe_eq_one.mp h)⟩

/-- The finite selected subgroup has a common identity neighborhood of
triviality on the full class group. -/
theorem unitary_torus_selected_neighborhood :
    ∀ᶠ q in 𝓝 (1 : Q), ∀ χ : unitaryTorusSelected L s hs f,
      (unitaryTorusExtend L s hs χ.val).toMul q = 1 := by
  apply eventually_all.mpr
  intro χ
  apply eventually_trivial_aux _ (Nat.card (unitaryTorusSelected L s hs f)) Nat.card_pos
  have h := congrArg Subtype.val (card_nsmul_eq_zero' (x := χ))
  change Nat.card (unitaryTorusSelected L s hs f) • χ.val = 0 at h
  exact congrArg toMul (by rw [← map_nsmul, h, map_zero] :
    Nat.card (unitaryTorusSelected L s hs f) • unitaryTorusExtend L s hs χ.val = 0)

end Characters

section Bump

variable {J R : Type*} [CommGroup R] [TopologicalSpace R] [T2Space A]
    [LocallyCompactSpace A] [BorelSpace (A ⧸ d.range)]
    (e : G × (A ⧸ d.range) ≃ᵐ A) {μ : Measure (A ⧸ d.range)} [SigmaFinite μ]
    [IsFiniteMeasureOnCompacts ω] [ω.IsOpenPosMeasure]
    (hμ : UnitaryTorusCounting d e ω μ)
    (L : (A ⧸ d.range) →ₜ* Multiplicative (J → ℝ))
    (s : Multiplicative (J → ℝ) →ₜ* (A ⧸ d.range)) (hs : ∀ u, L (s u) = u)
    (f : R →ₜ* (A ⧸ d.range)) [Finite (unitaryTorusSelected L s hs f)]

include hΓ hμ in
omit [BorelSpace (A ⧸ d.range)] in
/-- Shrink the adelic bump inside the common character kernel and periodize
it with the same quotient measure as in the Fourier coefficient. -/
theorem unitary_torus_bump {U : Set A} (hU : U ∈ 𝓝 (1 : A)) :
    ∃ b : A → ℝ, ∃ Φ : (A ⧸ d.range) → ℂ, Continuous b ∧ HasCompactSupport b ∧
      (∀ k, 0 ≤ b k) ∧ tsupport b ⊆ U ∧ (∫ k, b k ∂ω) = 1 ∧
      IsProbabilityMeasure (bumpMeasure ω b) ∧ (∀ᵐ k ∂bumpMeasure ω b, k ∈ U) ∧
      Continuous Φ ∧ HasCompactSupport Φ ∧
      (∀ a, Φ (QuotientGroup.mk a) = (periodize d.range b a : ℂ)) ∧
      (∀ χ : unitaryTorusSelected L s hs f,
        unitaryTorusFourierCoeff L s hs μ Φ χ.val = 1) := by
  let V := {q | ∀ χ : unitaryTorusSelected L s hs f,
    (unitaryTorusExtend L s hs χ.val).toMul q = 1}
  have hV : V ∈ 𝓝 (1 : A ⧸ d.range) := unitary_torus_selected_neighborhood L s hs f
  have hv : QuotientGroup.mk ⁻¹' V ∈ 𝓝 (1 : A) :=
    QuotientGroup.continuous_mk.continuousAt.preimage_mem_nhds (by simpa using hV)
  obtain ⟨b, hb, hc, hn, hsub, hi, hp, ha⟩ := exists_group_bump ω (inter_mem hU hv)
  obtain ⟨B, hB, hk, he, ht, hm⟩ := unitary_torus_periodize d hΓ e hμ hb hc
    (hb.integrable_of_hasCompactSupport hc)
  refine ⟨b, fun q ↦ (B q : ℂ), hb, hc, hn, hsub.trans inter_subset_left, hi, hp,
    ha.mono (fun _ h ↦ h.1), Complex.continuous_ofReal.comp hB,
    hk.comp_left (g := Complex.ofReal) Complex.ofReal_zero,
    fun a ↦ congrArg Complex.ofReal (he a), fun χ ↦ ?_⟩
  rw [unitaryTorusFourierCoeff]
  calc
    _ = ∫ q, (B q : ℂ) ∂μ := by
      apply integral_congr_ae
      filter_upwards with q
      by_cases hq : B q = 0
      · simp [hq]
      obtain ⟨a, ha, rfl⟩ := ht (subset_closure hq)
      rw [(hsub ha).2 χ, Circle.coe_one, inv_one, mul_one]
    _ = 1 := by rw [integral_complex_ofReal, hm, hi, Complex.ofReal_one]

end Bump

section Unfold

variable [MeasurableMul A] [ω.IsMulLeftInvariant]

include hΓ in
omit [MeasurableSpace G] [MeasurableSingletonClass G] in
/-- A property holding almost everywhere on the nonzero locus of the
periodization holds simultaneously at every rational translate of a
bump-distributed point. -/
theorem unitary_torus_unfold_ae (hb : Continuous b) (hn : ∀ k, 0 ≤ b k)
    (hc : HasCompactSupport b) {P : A → Prop}
    (hP : ∀ᵐ a ∂ω, periodize d.range b a ≠ 0 → P a) :
    ∀ᵐ k ∂bumpMeasure ω b, ∀ g, P (d g * k) := by
  apply ae_all_iff.mpr
  intro g
  rw [bumpMeasure, ae_withDensity_iff hb.measurable.ennreal_ofReal]
  filter_upwards [(measurePreserving_mul_left ω (d g)).quasiMeasurePreserving.ae hP] with k hk hk'
  apply hk
  have hp : 0 < b k := ENNReal.ofReal_pos.mp (pos_of_ne_zero hk')
  have hs := summable_of_finite_support (finite_periodize_support hΓ hc k)
  rw [periodize_mul_left d.range b ⟨d g, g, rfl⟩ k]
  have ht : b k ≤ periodize d.range b k := by
    simpa only [Subgroup.coe_one, one_mul] using hs.le_tsum (1 : d.range) (fun _ _ ↦ hn _)
  exact (hp.trans_le ht).ne'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SigmaFinite ω] {F : A → E}

omit [CommGroup G] in
private theorem integral_count_aux {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    {p : Y × G → E} (hp : Integrable p (ν.prod Measure.count)) :
    Integrable (fun y ↦ ∑' g, p (y, g)) ν ∧
      (∫ y, (∑' g, p (y, g)) ∂ν) = ∫ x, p x ∂ν.prod Measure.count := by
  have he : (fun y ↦ ∫ g, p (y, g) ∂Measure.count) =ᵐ[ν] fun y ↦ ∑' g, p (y, g) := by
    filter_upwards [hp.prod_right_ae] with y hy
    rw [integral_countable' hy]
    simp only [count_real_singleton, one_smul]
  exact ⟨hp.integral_prod_left.congr he, (integral_congr_ae he.symm).trans
    (integral_prod p hp).symm⟩

include hΓ in
/-- Unfold a periodized integral with absolute integrability on the
product of the bump measure and rational counting measure. -/
theorem unitary_torus_unfold (hd : Function.Injective d) (hb : Continuous b)
    (hn : ∀ k, 0 ≤ b k) (hc : HasCompactSupport b) (hF : StronglyMeasurable F)
    (hi : Integrable (fun a ↦ periodize d.range b a • F a) ω) :
    Integrable (fun p : A × G ↦ F (d p.2 * p.1)) ((bumpMeasure ω b).prod Measure.count) ∧
    Integrable (fun k ↦ ∑' g, F (d g * k)) (bumpMeasure ω b) ∧
    (∫ k, (∑' g, F (d g * k)) ∂bumpMeasure ω b) =
      ∫ a, periodize d.range b a • F a ∂ω := by
  let p := fun x : A × G ↦ F (d x.2 * x.1)
  let q := fun x : A × G ↦ b ((d x.2)⁻¹ * x.1) • F x.1
  letI : SFinite (bumpMeasure ω b) := by unfold bumpMeasure; infer_instance
  have ht (a : A) : Summable (fun g ↦ b ((d g)⁻¹ * a)) := by
    let u := (MonoidHom.ofInjective hd).toEquiv.trans (Equiv.inv d.range)
    apply summable_of_finite_support
    exact (finite_periodize_support hΓ hc a).preimage u.injective.injOn
  have he (a : A) : (∑' g, b ((d g)⁻¹ * a)) = periodize d.range b a :=
    ((MonoidHom.ofInjective hd).toEquiv.tsum_eq
      (fun γ : d.range ↦ b (γ.val⁻¹ * a))).trans (periodize_inv_tsum _ _ _)
  have hq : Integrable q (ω.prod Measure.count) := by
    have hm : StronglyMeasurable q :=
      (measurable_from_prod_countable (fun g ↦ hb.measurable.comp
        (measurable_const_mul (d g)⁻¹))).stronglyMeasurable.smul
          (hF.comp_measurable measurable_fst)
    have hf (a : A) : Integrable (fun g ↦ q (a, g)) Measure.count := by
      apply integrable_count_iff.mpr
      simpa only [q, norm_smul, Real.norm_of_nonneg (hn _), smul_eq_mul] using
        (ht a).mul_right ‖F a‖
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_of_all _ hf, ?_⟩
    apply hi.norm.congr
    apply ae_of_all
    intro a
    dsimp only
    rw [integral_countable' (hf a).norm]
    simp only [count_real_singleton, one_smul, q, norm_smul, Real.norm_of_nonneg (hn _),
      Real.norm_of_nonneg (periodize_nonneg _ hn _), (ht a).tsum_mul_right, he]
  have hp : Integrable p ((bumpMeasure ω b).prod Measure.count) := by
    have hm : StronglyMeasurable p := hF.comp_measurable
      (measurable_from_prod_countable fun g ↦ measurable_const_mul (d g))
    have he (g : G) (k : A) : b k • p (k, g) = q (d g * k, g) := by
      simp only [p, q, inv_mul_cancel_left]
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hq.prod_left_ae] with g hg
      rw [integrable_bumpMeasure_iff ω hb hn]
      exact (hg.comp_mul_left (d g)).congr (ae_of_all _ fun k ↦ (he g k).symm)
    · apply hq.integral_norm_prod_right.congr
      apply ae_of_all
      intro g
      dsimp only
      rw [integral_bumpMeasure hb hn,
        ← integral_mul_left_eq_self (fun a ↦ ‖q (a, g)‖) (d g)]
      apply integral_congr_ae
      filter_upwards with k
      rw [← he, norm_smul, Real.norm_of_nonneg (hn k), smul_eq_mul]
  obtain ⟨hpi, hpe⟩ := integral_count_aux hp
  refine ⟨hp, hpi, hpe.trans ?_⟩
  rw [integral_prod_symm _ hp]
  calc
    _ = ∫ x, q x ∂ω.prod Measure.count := by
      rw [integral_prod_symm _ hq]
      apply integral_congr_ae
      filter_upwards with g
      rw [integral_bumpMeasure hb hn,
        ← integral_mul_left_eq_self (fun a ↦ q (a, g)) (d g)]
      simp only [p, q, inv_mul_cancel_left]
    _ = _ := by
      rw [← (integral_count_aux hq).2]
      apply integral_congr_ae
      filter_upwards with a
      rw [show (∑' g, q (a, g)) = (∑' g, b ((d g)⁻¹ * a)) • F a from
        (ht a).tsum_smul_const (F a), he]

end Unfold

end Manin
