import Manin.UnitaryActualTorusBump
import Manin.Motion
import Manin.SmallAverages
import Manin.VolumeBound
import Mathlib.Topology.UrysohnsLemma

/-! §8, Proposition 8.4 (v1 lines 2715–2728). The counting chart on the
torus and the semidirect product chart on the open orbit have distinct
roles. The first unfolds the bump. In the second, conjugation transports
unipotent Haar measure and right translation perturbs the heights. -/

namespace Manin

open MeasureTheory NumberField Filter Topology Set
open scoped ENNReal

variable {F : Type} [Field F] [NumberField F] {A G N Y Z V W : Type*}
    [CommGroup A] [TopologicalSpace A] [MeasurableSpace A] [CommGroup G]
    [MeasurableSpace G] [MeasurableSpace N] [MeasurableSpace Y] [TopologicalSpace Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Independent geometric and measure inputs. The last height coordinate
is the logarithm of the reciprocal of the positive density. -/
structure UnitaryTorusOrbit (F : Type) [Field F] [NumberField F] (d : G →* A)
    (da : Measure A) (dn : Measure N) (ν : Measure Y) (u : Y → V) (ι : Y → Z)
    (a : Y → A) where
  pair : A × N ≃ᵐ Y
  base : ∀ p, a (pair p) = p.1
  w : Y → ℝ
  pos : ∀ y, 0 < w y
  measurable : Measurable w
  density : ν.map pair.symm =
    (da.prod dn).withDensity (fun p ↦ ENNReal.ofReal (w (pair p)))
  conj : A → N ≃ᵐ N
  det : A →ₜ* NarrowIdele F
  haar : ∀ k, dn.map (conj k) = ENNReal.ofReal (unitaryNorm (det k))⁻¹ • dn
  move : A → Y → Y
  move_one : ∀ y, move 1 y = y
  right : ∀ k x n, move k (pair (x, n)) = pair (x * k, (conj k).symm n)
  act : A × Z → Z
  continuous : Continuous act
  act_one : ∀ z, act (1, z) = z
  orbit : ∀ k y, ι (move k y) = act (k, ι y)
  ratios : LocalMetricRatios
    (fun k y ↦ (u (move k y), -Real.log (w (move k y)))) (fun k y ↦ ι (move k y))

variable {d : G →* A} {da : Measure A} {dn : Measure N} {ν : Measure Y}
    {u : Y → V} {ι : Y → Z} {a : Y → A} (D : UnitaryTorusOrbit F d da dn ν u ι a)

omit [MeasurableSpace A] in
/-- The modulus of the determinant character is continuous at the identity. -/
theorem unitary_torus_jacobian (det : A →ₜ* NarrowIdele F) :
    Tendsto (fun k ↦ unitaryNorm (det k)) (𝓝 (1 : A)) (𝓝 1) := by
  have h := ((unitaryNorm_continuous F).comp (map_continuous det)).tendsto 1
  simpa only [Function.comp_apply, map_one, show unitaryNorm (1 : NarrowIdele F) = 1 from
    map_one (unitaryNormHom F)] using h

private noncomputable def torusSlice (f : Y → ℂ) (k : A) (p : G × N) : ℂ :=
  let y := D.pair (d p.1 * k, (D.conj k).symm p.2)
  (unitaryNorm (D.det k))⁻¹ • (D.w y • f y)

omit [MeasurableSpace G] in
private theorem torusSlice_one (f : Y → ℂ) (p : G × N) :
    torusSlice D f 1 p = D.w (D.pair (d p.1, p.2)) • f (D.pair (d p.1, p.2)) := by
  have h := D.right 1 (d p.1) p.2
  have he : (D.conj 1).symm p.2 = p.2 := by
    rw [D.move_one, mul_one] at h
    exact (congrArg Prod.snd (D.pair.injective h)).symm
  simp only [torusSlice, he, mul_one, map_one, show unitaryNorm (1 : NarrowIdele F) = 1 from
    map_one (unitaryNormHom F), inv_one, one_smul]

omit [MeasurableSpace G] in
private theorem torusSlice_integral (f : Y → ℂ) (k : A) (g : G) :
    (∫ n, torusSlice D f k (g, n) ∂dn) =
      ∫ n, D.w (D.pair (d g * k, n)) • f (D.pair (d g * k, n)) ∂dn := by
  let h := fun n ↦ D.w (D.pair (d g * k, n)) • f (D.pair (d g * k, n))
  have he := integral_map_equiv (μ := dn) (D.conj k) (fun n ↦ h ((D.conj k).symm n))
  rw [D.haar, integral_smul_measure, ENNReal.toReal_ofReal
    (inv_nonneg.mpr (unitaryNorm_pos _).le)] at he
  simpa only [torusSlice, h, MeasurableEquiv.symm_apply_apply, integral_smul] using he

section Unfold

variable [Countable G] [MeasurableSingletonClass G] [SigmaFinite dn] [MeasurableMul A]

private theorem torusSlice_integrable {f : Y → ℂ} (hf : Measurable f) (k : A)
    (h : ∀ g, Integrable (fun n ↦ D.w (D.pair (d g * k, n)) •
      f (D.pair (d g * k, n))) dn)
    (hi : Integrable (fun g ↦ ∫ n, ‖D.w (D.pair (d g * k, n)) •
      f (D.pair (d g * k, n))‖ ∂dn) Measure.count) :
    Integrable (torusSlice D f k) (Measure.count.prod dn) := by
  have hm : Measurable (torusSlice D f k) := by
    have hp : Measurable (fun p : G × N ↦ D.pair (d p.1 * k, (D.conj k).symm p.2)) :=
      D.pair.measurable.comp (((measurable_of_countable d).comp measurable_fst).mul_const k
        |>.prodMk ((D.conj k).symm.measurable.comp measurable_snd))
    exact measurable_const.smul ((D.measurable.comp hp).smul (hf.comp hp))
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · apply Measure.ae_count_iff.mpr
    intro g
    let h' := fun n ↦ torusSlice D f k (g, n)
    have hx := (integrable_map_equiv (μ := dn) (D.conj k) h')
    rw [D.haar, integrable_smul_measure
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr (unitaryNorm_pos _))).ne' ENNReal.ofReal_ne_top] at hx
    apply hx.mpr
    simpa only [h', torusSlice, Function.comp_def, MeasurableEquiv.symm_apply_apply] using
      (h g).smul (unitaryNorm (D.det k))⁻¹
  · refine hi.congr (Eventually.of_forall fun g ↦ ?_)
    let h' := fun n ↦ ‖D.w (D.pair (d g * k, n)) • f (D.pair (d g * k, n))‖
    have he := integral_map_equiv (μ := dn) (D.conj k) (fun n ↦ h' ((D.conj k).symm n))
    rw [D.haar, integral_smul_measure, ENNReal.toReal_ofReal
      (inv_nonneg.mpr (unitaryNorm_pos _).le)] at he
    simpa only [torusSlice, h', MeasurableEquiv.symm_apply_apply, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (unitaryNorm_pos _).le), integral_const_mul,
      smul_eq_mul] using he.symm

variable [IsTopologicalGroup A] [BorelSpace A] [SigmaFinite da]
    [da.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts da] [DiscreteTopology d.range]

omit [IsFiniteMeasureOnCompacts da] in
/-- Unfold the periodized factor before applying the semidirect change of
variables. Integrability of every rational fiber holds for almost all k. -/
private theorem torusSlice_average (hd : Function.Injective d) (hΓ : IsClosed (d.range : Set A))
    {b : A → ℝ} (hb : Continuous b) (hn : ∀ k, 0 ≤ b k) (hc : HasCompactSupport b)
    {f : Y → ℂ} (hf : Measurable f)
    (hi : Integrable (fun y ↦ periodize d.range b (a y) • f y) ν) :
    (∀ᵐ k ∂bumpMeasure da b, Integrable (torusSlice D f k) (Measure.count.prod dn)) ∧
    Integrable (fun k ↦ ∫ p, torusSlice D f k p ∂Measure.count.prod dn) (bumpMeasure da b) ∧
    (∫ k, ∫ p, torusSlice D f k p ∂Measure.count.prod dn ∂bumpMeasure da b) =
      ∫ y, periodize d.range b (a y) • f y ∂ν := by
  let g := fun p : A × N ↦ D.w (D.pair p) • f (D.pair p)
  let r := periodize d.range b
  have hg : StronglyMeasurable g :=
    ((D.measurable.comp D.pair.measurable).smul (hf.comp D.pair.measurable)).stronglyMeasurable
  have hw : Measurable (fun p ↦ ENNReal.ofReal (D.w (D.pair p))) :=
    (D.measurable.comp D.pair.measurable).ennreal_ofReal
  have hprod : Integrable (fun p ↦ r p.1 • g p) (da.prod dn) := by
    have h := (integrable_map_equiv D.pair.symm
      (fun p ↦ r (a (D.pair p)) • f (D.pair p))).mpr (by simpa [r, Function.comp_def] using hi)
    rw [D.density, integrable_withDensity_iff_integrable_smul' hw
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at h
    simpa only [D.base, ENNReal.toReal_ofReal (D.pos _).le, g, smul_comm (D.w _) (r _)] using h
  have hF : Integrable (fun x ↦ r x • ∫ n, g (x,n) ∂dn) da := by
    simpa only [integral_smul] using hprod.integral_prod_left
  have hN : Integrable (fun x ↦ r x • ∫ n, ‖g (x,n)‖ ∂dn) da := by
    have hpos : ∀ x, 0 ≤ r x := periodize_nonneg d.range hn
    simpa only [norm_smul, Real.norm_of_nonneg (hpos _), integral_const_mul, smul_eq_mul] using
      hprod.integral_norm_prod_left
  letI : SFinite (bumpMeasure da b) := by unfold bumpMeasure; infer_instance
  obtain ⟨_, hsum, heq⟩ := unitary_torus_unfold d hΓ hd hb hn hc hg.integral_prod_right' hF
  have hnorm := (unitary_torus_unfold d hΓ hd hb hn hc
    hg.norm.integral_prod_right' hN).1.prod_right_ae
  have hs := unitary_torus_unfold_ae d hΓ hb hn hc
    (P := fun x ↦ Integrable (fun n ↦ g (x,n)) dn) (by
      filter_upwards [hprod.prod_right_ae] with x hx h
      exact (integrable_smul_iff h _).mp hx)
  have hk : ∀ᵐ k ∂bumpMeasure da b, Integrable (torusSlice D f k) (Measure.count.prod dn) := by
    filter_upwards [hs, hnorm] with k hk hi'
    exact torusSlice_integrable D hf k hk hi'
  have hsum' : (fun k ↦ ∑' γ, ∫ n, g (d γ * k,n) ∂dn) =ᵐ[bumpMeasure da b]
      fun k ↦ ∫ p, torusSlice D f k p ∂Measure.count.prod dn := by
    filter_upwards [hk] with k hk'
    rw [integral_prod _ hk', integral_countable' hk'.integral_prod_left]
    simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul,
      torusSlice_integral, g]
  refine ⟨hk, hsum.congr hsum', ?_⟩
  rw [← integral_congr_ae hsum', heq]
  have he : (∫ p, r p.1 • g p ∂da.prod dn) =
      ∫ x, periodize d.range b x • ∫ n, g (x,n) ∂dn ∂da := by
    rw [integral_prod _ hprod]
    simp only [integral_smul, r]
  rw [← he]
  have h := integral_map_equiv (μ := ν) D.pair.symm (fun p ↦ r (a (D.pair p)) • f (D.pair p))
  rw [D.density, integral_withDensity_eq_integral_toReal_smul hw
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at h
  simpa only [D.base, ENNReal.toReal_ofReal (D.pos _).le, g, smul_comm (D.w _) (r _),
    MeasurableEquiv.apply_symm_apply, r] using h

end Unfold

section Perturbation

variable [CompactSpace Z] [LocallyCompactSpace A] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [ProperSpace W] (π : V →L[ℝ] W)

private noncomputable def torusWeight (F₀ : A × Z → V × ℝ) (p : A × Z) : ℝ :=
  (unitaryNorm (D.det p.1))⁻¹ * Real.exp (-(F₀ p).2)

omit [MeasurableSpace G] [CompactSpace Z] [LocallyCompactSpace A] in
private theorem torusWeight_continuous {F₀ : A × Z → V × ℝ} (hF : Continuous F₀) :
    Continuous (torusWeight D F₀) :=
  (((unitaryNorm_continuous F).comp ((map_continuous D.det).comp continuous_fst)).inv₀
    (fun p ↦ (unitaryNorm_pos (D.det p.1)).ne')).mul (Real.continuous_exp.comp hF.snd.neg)

omit [MeasurableSpace G] [CompactSpace Z] [LocallyCompactSpace A] in
private theorem torusWeight_one {F₀ : A × Z → V × ℝ} (hF : ∀ z, F₀ (1, z) = 0) (z : Z) :
    torusWeight D F₀ (1, z) = 1 := by
  simp only [torusWeight, map_one, show unitaryNorm (1 : NarrowIdele F) = 1 from
    map_one (unitaryNormHom F), inv_one, hF, Prod.snd_zero, neg_zero, Real.exp_zero, one_mul]

omit [MeasurableSpace G] [CompactSpace Z] [ProperSpace W] in
private theorem torusMotion :
    ∃ F₀ : A × Z → V × ℝ, Continuous F₀ ∧ (∀ z, F₀ (1, z) = 0) ∧
      ∀ᶠ k in 𝓝 (1 : A), ∀ y,
        π (u (D.move k y)) = π (u y) + π (F₀ (k, ι y)).1 ∧
        (unitaryNorm (D.det k))⁻¹ * D.w (D.move k y) = D.w y * torusWeight D F₀ (k, ι y) := by
  obtain ⟨K, hK, hK'⟩ := exists_compact_mem_nhds (1 : A)
  obtain ⟨F₀, hF, h1, h⟩ := displacement_of_ratios D.ratios hK
  refine ⟨F₀, hF, h1, ?_⟩
  filter_upwards [hK'] with k hk y
  have he := h k hk 1 y
  simp only [one_mul, D.move_one] at he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  change u (D.move k y) - u y = _ at h₁
  change -Real.log (D.w (D.move k y)) - -Real.log (D.w y) = _ at h₂
  constructor
  · rw [← h₁, map_sub]
    abel
  · rw [torusWeight, ← h₂, show -(-Real.log (D.w (D.move k y)) - -Real.log (D.w y)) =
        Real.log (D.w (D.move k y)) - Real.log (D.w y) by ring, Real.exp_sub,
        Real.exp_log (D.pos _), Real.exp_log (D.pos _)]
    field_simp [(D.pos y).ne', (unitaryNorm_pos (D.det k)).ne']
    ring

omit [MeasurableSpace G] in
private theorem torusPerturbation {φ : Z → ℂ} {ψ : W → ℂ} (hφ : Continuous φ)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    ∃ r : ℝ, (∀ w, ψ w ≠ 0 → ‖w‖ ≤ r) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ k in 𝓝 (1 : A), ∀ y t,
      ‖((unitaryNorm (D.det k))⁻¹ * D.w (D.move k y)) •
        (φ (ι (D.move k y)) * ψ (π (u (D.move k y)) - t)) -
        D.w y • (φ (ι y) * ψ (π (u y) - t))‖ ≤
      ε * (Metric.closedBall t r).indicator (fun _ ↦ D.w y) (π (u y)) := by
  obtain ⟨F₀, hF, h1, hM⟩ := torusMotion D π
  obtain ⟨R, hR⟩ := hc.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
  have hz (w : W) (hw : R < ‖w‖) : ψ w = 0 :=
    by_contra fun hn ↦ (not_le.mpr hw) (hR w (subset_closure hn))
  let r := R + 1
  refine ⟨r, fun w hw ↦ (hR w (subset_closure hw)).trans
    (le_add_of_nonneg_right zero_le_one), fun ε hε ↦ ?_⟩
  let v := fun p : A × Z ↦ π (F₀ p).1
  have hv : Continuous v := π.continuous.comp hF.fst
  have hsmall : ∀ᶠ k in 𝓝 (1 : A), ∀ z ∈ (univ : Set Z), ‖v (k,z)‖ < 1 := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro z _
    exact (hv.norm.tendsto (1,z)).eventually (gt_mem_nhds (by simp [v, h1]))
  let err := fun p : A × Z × W ↦ ‖torusWeight D F₀ (p.1,p.2.1) •
    (φ (D.act (p.1,p.2.1)) * ψ (p.2.2 + v (p.1,p.2.1))) - φ p.2.1 * ψ p.2.2‖
  have herr : Continuous err := by
    have hw := torusWeight_continuous D hF
    have ha := D.continuous
    unfold err
    fun_prop
  have hnear : ∀ᶠ k in 𝓝 (1 : A), ∀ p ∈ (univ : Set Z) ×ˢ Metric.closedBall (0 : W) r,
      err (k,p) < ε := by
    apply (isCompact_univ.prod (isCompact_closedBall _ _)).eventually_forall_of_forall_eventually
    intro p _
    exact (herr.tendsto (1,p)).eventually (gt_mem_nhds
      (by simpa [err, torusWeight_one D h1, D.act_one, v, h1] using hε))
  filter_upwards [hM, hsmall, hnear] with k hk hs he y t
  rw [(hk y).1, (hk y).2, D.orbit, add_sub_right_comm, mul_smul, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (D.pos _).le]
  by_cases h : π (u y) ∈ Metric.closedBall t r
  · rw [indicator_of_mem h, mul_comm ε]
    exact mul_le_mul_of_nonneg_left (he (ι y, π (u y) - t) ⟨mem_univ _,
      by simpa only [Metric.mem_closedBall, dist_zero_right, dist_eq_norm, sub_zero] using h⟩).le
      (D.pos y).le
  · rw [indicator_of_not_mem h]
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at h
    have h₁ := hz (π (u y) - t) (by unfold r at h; linarith)
    have h₂ := hz (π (u y) - t + v (k, ι y)) (by
      have htri := norm_sub_le (π (u y) - t + v (k, ι y)) (v (k, ι y))
      rw [add_sub_cancel_right] at htri
      unfold r at h
      linarith [hs (ι y) (mem_univ _)])
    simp only [← show v (k, ι y) = π (F₀ (k, ι y)).1 from rfl, h₁, h₂, mul_zero,
      smul_zero, sub_self, norm_zero, le_refl]

end Perturbation

section Bounds

variable {J : Type*} [Fintype J] [NormedAddCommGroup W] [NormedSpace ℝ W] [ProperSpace W]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] [CompactSpace Z]
    [Countable G] [MeasurableSingletonClass G] [SigmaFinite dn]
    [IsTopologicalGroup A] [BorelSpace A] [MeasurableMul A] [SigmaFinite da]
    [da.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts da] [DiscreteTopology d.range]
    [LocallyCompactSpace A] [MeasurableSpace (A ⧸ d.range)]
    [OpensMeasurableSpace (A ⧸ d.range)]
    (j : V ≃L[ℝ] W × (J → ℝ)) (L : (A ⧸ d.range) →ₜ* Multiplicative (J → ℝ))
    (hlog : ∀ y, (L (QuotientGroup.mk (a y))).toAdd = (j (u y)).2)
    (hu : Measurable u) (hι : Measurable ι)
    (ha : Measurable fun y ↦ (QuotientGroup.mk (a y) : A ⧸ d.range))
    (hbox : VolumeBoxBound ν u)

private noncomputable def torusTest (φ : C(Z, ℂ)) (ψ : W → ℂ) (t : W) (y : Y) :=
  φ (ι y) * ψ ((j (u y)).1 - t)

include hlog hu hι ha hbox in
omit [MeasurableSpace A] [MeasurableSpace G] [Countable G] [MeasurableSingletonClass G]
    [IsTopologicalGroup A] [BorelSpace A] [MeasurableMul A] [DiscreteTopology d.range]
    [LocallyCompactSpace A] in
private theorem torusSmoothed (Φ : C(A ⧸ d.range, ℂ)) (hΦ : HasCompactSupport Φ)
    (φ : C(Z, ℂ)) {ψ : W → ℂ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, Integrable (fun y ↦ Φ (QuotientGroup.mk (a y)) *
      torusTest (ι := ι) (u := u) j φ ψ t y) ν ∧
      ‖∫ y, Φ (QuotientGroup.mk (a y)) * torusTest (ι := ι) (u := u) j φ ψ t y ∂ν‖ ≤ M := by
  let K := (fun q ↦ (L q).toAdd) '' tsupport Φ
  have hK : IsCompact K := hΦ.isCompact.image (continuous_toAdd.comp (map_continuous L))
  have hk := j.toHomeomorph.isCompact_preimage.mpr (hc.isCompact.prod hK)
  obtain ⟨r, hr⟩ := hk.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨C, hC⟩ := hΦ.isCompact.exists_bound_of_continuousOn Φ.continuous.continuousOn
  obtain ⟨B, hB⟩ := hc.isCompact.exists_bound_of_continuousOn hψ.continuousOn
  obtain ⟨m, hm, hv⟩ := hbox r
  let M := |C| * (‖φ‖ * |B|)
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨m.toReal * M, mul_nonneg ENNReal.toReal_nonneg hM, fun t ↦ ?_⟩
  let S := u ⁻¹' Metric.closedBall (j.symm (t, 0)) r
  have hS : MeasurableSet S := hu measurableSet_closedBall
  let g := S.indicator (fun _ ↦ M)
  have hi : Integrable g ν := (integrable_indicator_iff hS).mpr
    (integrableOn_const.mpr (Or.inr ((hv _).trans_lt hm.lt_top)))
  have hle (y : Y) : ‖Φ (QuotientGroup.mk (a y)) *
      torusTest (ι := ι) (u := u) j φ ψ t y‖ ≤ g y := by
    by_cases he : Φ (QuotientGroup.mk (a y)) * torusTest (ι := ι) (u := u) j φ ψ t y = 0
    · rw [he, norm_zero]
      exact indicator_nonneg (fun _ _ ↦ hM) _
    have hq : QuotientGroup.mk (a y) ∈ tsupport Φ := subset_closure
      (show Φ (QuotientGroup.mk (a y)) ≠ 0 from
      fun h ↦ he (mul_eq_zero_of_left h _))
    have hw : (j (u y)).1 - t ∈ tsupport ψ := subset_closure
      (show ψ ((j (u y)).1 - t) ≠ 0 from
      fun h ↦ he (mul_eq_zero_of_right _ (mul_eq_zero_of_right _ h)))
    have hy : y ∈ S := by
      change u y ∈ Metric.closedBall _ _
      rw [Metric.mem_closedBall, dist_eq_norm]
      apply hr
      change j (u y - j.symm (t, 0)) ∈ tsupport ψ ×ˢ K
      rw [map_sub, j.apply_symm_apply]
      exact ⟨hw, _, hq, by rw [Prod.snd_sub, sub_zero]; exact hlog y⟩
    rw [show g y = M from indicator_of_mem hy _, torusTest, norm_mul, norm_mul]
    exact mul_le_mul ((hC _ hq).trans (le_abs_self _))
      (mul_le_mul (φ.norm_coe_le_norm _) ((hB _ hw).trans (le_abs_self _))
        (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (abs_nonneg _)
  have hf : Measurable (fun y ↦ Φ (QuotientGroup.mk (a y)) * torusTest (ι := ι)
      (u := u) j φ ψ t y) :=
    (Φ.continuous.measurable.comp ha).mul ((φ.continuous.measurable.comp hι).mul
      (hψ.measurable.comp ((j.continuous.measurable.comp hu).fst.sub measurable_const)))
  refine ⟨hi.mono' hf.aestronglyMeasurable (Eventually.of_forall hle),
    (norm_integral_le_of_norm_le hi (Eventually.of_forall hle)).trans ?_⟩
  rw [show g = S.indicator (fun _ ↦ M) from rfl, integral_indicator_const _ hS, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hm (hv _)) hM


private noncomputable def torusBox (r : ℝ) (t : W) (p : G × N) : ℝ :=
  let y := D.pair (d p.1, p.2)
  (Metric.closedBall t r).indicator (fun _ ↦ D.w y) (j (u y)).1

include hlog hu hι ha hbox in
omit [IsFiniteMeasureOnCompacts da] [LocallyCompactSpace A] in
private theorem torusAverage (hd : Function.Injective d) (hΓ : IsClosed (d.range : Set A))
    {b : A → ℝ} (hb : Continuous b) (hn : ∀ k, 0 ≤ b k) (hc : HasCompactSupport b)
    (Φ : C(A ⧸ d.range, ℂ)) (hΦ : HasCompactSupport Φ)
    (he : ∀ x, Φ (QuotientGroup.mk x) = (periodize d.range b x : ℂ))
    (φ : C(Z, ℂ)) {ψ : W → ℂ} (hψ : Continuous ψ) (hk : HasCompactSupport ψ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t,
      let f := torusTest (ι := ι) (u := u) j φ ψ t
      let S := fun k ↦ ∫ p, torusSlice D f k p ∂Measure.count.prod dn
      (∀ᵐ k ∂bumpMeasure da b, Integrable (torusSlice D f k) (Measure.count.prod dn)) ∧
      Integrable S (bumpMeasure da b) ∧
      (∫ k, S k ∂bumpMeasure da b) = ∫ y, Φ (QuotientGroup.mk (a y)) * f y ∂ν ∧
      ‖∫ k, S k ∂bumpMeasure da b‖ ≤ M := by
  obtain ⟨M, hM, h⟩ := torusSmoothed j L hlog hu hι ha hbox Φ hΦ φ hψ hk
  refine ⟨M, hM, fun t ↦ ?_⟩
  let f := torusTest (ι := ι) (u := u) j φ ψ t
  have hf : Measurable f := (φ.continuous.measurable.comp hι).mul
    (hψ.measurable.comp ((j.continuous.measurable.comp hu).fst.sub measurable_const))
  have hi : Integrable (fun y ↦ periodize d.range b (a y) • f y) ν := by
    simpa only [he, Complex.real_smul, f] using (h t).1
  obtain ⟨h₁, h₂, h₃⟩ := torusSlice_average D hd hΓ hb hn hc hf hi
  simp only [Complex.real_smul, ← he] at h₃
  exact ⟨h₁, h₂, h₃, by rw [h₃]; exact (h t).2⟩

omit [MeasurableSpace G] [Fintype J] [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W]
    [BorelSpace W]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] [Countable G] [MeasurableSingletonClass G]
    [SigmaFinite dn] [IsTopologicalGroup A] [BorelSpace A] [MeasurableMul A] [SigmaFinite da]
    [da.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts da] [DiscreteTopology d.range]
    [MeasurableSpace (A ⧸ d.range)] [OpensMeasurableSpace (A ⧸ d.range)] in
private theorem torusCutoff (r : ℝ) :
    ∃ ψ : W → ℝ, Continuous ψ ∧ HasCompactSupport ψ ∧ (∀ x, 0 ≤ ψ x) ∧
      ∀ᶠ k in 𝓝 (1 : A), ∀ t p,
        torusBox D j r t p ≤ 2 * ‖torusSlice D
          (torusTest (ι := ι) (u := u) j 1 (fun x ↦ (ψ x : ℂ)) t) k p‖ := by
  obtain ⟨f, hf, _, hc, hn⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_closedBall (0 : W) (r + 1)) isClosed_empty (disjoint_empty _)
  refine ⟨f, f.continuous, hc, fun x ↦ (hn x).1, ?_⟩
  let π := (ContinuousLinearMap.fst ℝ W (J → ℝ)).comp j.toContinuousLinearMap
  obtain ⟨F₀, hF, h1, hM⟩ := torusMotion D π
  have hv := (π.continuous.comp hF.fst).norm
  have hw := torusWeight_continuous D hF
  have hnear : ∀ᶠ k in 𝓝 (1 : A), ∀ z ∈ (univ : Set Z),
      ‖π (F₀ (k,z)).1‖ < 1 ∧ 1 / 2 < torusWeight D F₀ (k,z) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro z _
    exact ((hv.tendsto (1,z)).eventually (gt_mem_nhds (by simp [h1]))).and
      ((hw.tendsto (1,z)).eventually (lt_mem_nhds (by rw [torusWeight_one D h1]; norm_num)))
  filter_upwards [hM, hnear] with k hk hn' t p
  let y := D.pair (d p.1, p.2)
  change (Metric.closedBall t r).indicator (fun _ ↦ D.w y) (π (u y)) ≤ _
  by_cases he : π (u y) ∈ Metric.closedBall t r
  · have hu' : π (u (D.move k y)) - t ∈ Metric.closedBall (0 : W) (r + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right, (hk y).1, add_sub_right_comm]
      rw [Metric.mem_closedBall, dist_eq_norm] at he
      exact (norm_add_le _ _).trans (add_le_add he (hn' _ (mem_univ _)).1.le)
    have hψ : f ((j (u (D.move k y))).1 - t) = 1 := hf hu'
    rw [indicator_of_mem he, torusSlice, ← D.right, torusTest, ContinuousMap.one_apply,
      hψ, Complex.ofReal_one, mul_one, ← mul_smul, (hk y).2, norm_smul, norm_one, mul_one,
      Real.norm_of_nonneg (mul_nonneg (D.pos y).le
        (lt_trans (by norm_num) (hn' _ (mem_univ _)).2).le)]
    nlinarith [(D.pos y).le, (hn' (ι y) (mem_univ _)).2]
  · rw [indicator_of_not_mem he]
    positivity


omit [Fintype J] [ProperSpace W] [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W]
    [BorelSpace W] [MeasurableSpace Z] [OpensMeasurableSpace Z] [CompactSpace Z]
    [Countable G] [MeasurableSingletonClass G] [SigmaFinite dn] [IsTopologicalGroup A]
    [BorelSpace A] [MeasurableMul A] [SigmaFinite da] [da.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts da] [DiscreteTopology d.range] [LocallyCompactSpace A]
    [MeasurableSpace (A ⧸ d.range)] [OpensMeasurableSpace (A ⧸ d.range)] in
private theorem torusPositive {ψ : W → ℝ} (hn : ∀ x, 0 ≤ ψ x) (t : W) (k : A) :
    let f := torusSlice D (torusTest (ι := ι) (u := u) j 1 (fun x ↦ (ψ x : ℂ)) t) k
    (∫ p, f p ∂Measure.count.prod dn) =
      ((∫ p, ‖f p‖ ∂Measure.count.prod dn) : ℂ) := by
  intro f
  apply integral_congr_ae
  filter_upwards with p
  simp only [f, torusSlice, torusTest, ContinuousMap.one_apply, one_mul, Complex.real_smul,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (unitaryNorm_pos _).le),
    Real.norm_of_nonneg (D.pos _).le, Real.norm_of_nonneg (hn _), Complex.ofReal_mul]

include hlog hu hι ha hbox in
omit [IsFiniteMeasureOnCompacts da] in
private theorem torusBox_bound (hd : Function.Injective d) (hΓ : IsClosed (d.range : Set A))
    (hbumps : ∀ U ∈ 𝓝 (1 : A), ∃ (b : A → ℝ) (Φ : C(A ⧸ d.range, ℂ)),
      Continuous b ∧ HasCompactSupport b ∧ (∀ k, 0 ≤ b k) ∧
      IsProbabilityMeasure (bumpMeasure da b) ∧ (∀ᵐ k ∂bumpMeasure da b, k ∈ U) ∧
      HasCompactSupport Φ ∧ ∀ x, Φ (QuotientGroup.mk x) = (periodize d.range b x : ℂ))
    (r : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, Integrable (torusBox D j r t) (Measure.count.prod dn) ∧
      (∫ p, torusBox D j r t p ∂Measure.count.prod dn) ≤ M := by
  obtain ⟨ψ, hψ, hc, hn, hcut⟩ := torusCutoff D j r
  obtain ⟨b, Φ, hb, hk, hbn, hp, hs, hΦ, he⟩ := hbumps _ hcut
  letI : IsProbabilityMeasure (bumpMeasure da b) := hp
  obtain ⟨M, hM, h⟩ := torusAverage D j L hlog hu hι ha hbox hd hΓ hb hbn hk Φ hΦ he 1
    (Complex.continuous_ofReal.comp hψ) (hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero)
  refine ⟨2 * M, by positivity, fun t ↦ ?_⟩
  obtain ⟨hi, hS, _, hbound⟩ := h t
  let f := torusTest (ι := ι) (u := u) j 1 (fun x ↦ (ψ x : ℂ)) t
  let S := fun k ↦ ∫ p, torusSlice D f k p ∂Measure.count.prod dn
  have hm : Measurable (torusBox D j r t) := by
    have hy : Measurable (fun p : G × N ↦ D.pair (d p.1, p.2)) :=
      D.pair.measurable.comp (((measurable_of_countable d).comp measurable_fst).prodMk
        measurable_snd)
    exact (D.measurable.comp hy).indicator
      (((j.continuous.measurable.comp (hu.comp hy)).fst) measurableSet_closedBall)
  have hnn (p) : 0 ≤ torusBox D j r t p :=
    indicator_nonneg (fun _ _ ↦ (D.pos _).le) _
  have hle : ∀ᵐ k ∂bumpMeasure da b, Integrable (torusBox D j r t) (Measure.count.prod dn) ∧
      (∫ p, torusBox D j r t p ∂Measure.count.prod dn) ≤ 2 * (S k).re := by
    filter_upwards [hi, hs] with k hk' hk''
    have hg := hk'.norm.const_mul (2 : ℝ)
    have hdom (p) : torusBox D j r t p ≤ 2 * ‖torusSlice D f k p‖ := hk'' t p
    refine ⟨hg.mono' hm.aestronglyMeasurable (Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (hnn p)]
      exact hdom p), (integral_mono_of_nonneg (Eventually.of_forall hnn) hg
      (Eventually.of_forall hdom)).trans_eq ?_⟩
    rw [integral_const_mul, show S k = _ from torusPositive D j hn t k]
    simp only [Complex.ofReal_re, integral_complex_ofReal]
    rfl
  refine ⟨hle.exists.choose_spec.1, ?_⟩
  have h' := integral_mono_ae (integrable_const _) (hS.re.const_mul (2 : ℝ))
    (hle.mono fun _ hk' ↦ hk'.2)
  rw [integral_const, measureReal_univ_eq_one, one_smul, integral_const_mul, integral_re hS] at h'
  exact h'.trans (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans hbound) (by norm_num))

end Bounds

section Partial

variable {J : Type*} [Fintype J] [NormedAddCommGroup W] [NormedSpace ℝ W] [ProperSpace W]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] [CompactSpace Z]
    [Countable G] [MeasurableSingletonClass G] [SigmaFinite dn]
    [IsTopologicalGroup A] [BorelSpace A] [MeasurableMul A] [SigmaFinite da]
    [da.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts da] [DiscreteTopology d.range]
    [LocallyCompactSpace A] [BorelSpace (A ⧸ d.range)]
    (j : V ≃L[ℝ] W × (J → ℝ)) (L : (A ⧸ d.range) →ₜ* Multiplicative (J → ℝ))
    (hlog : ∀ y, (L (QuotientGroup.mk (a y))).toAdd = (j (u y)).2)
    (hu : Measurable u) (hι : Measurable ι)
    (ha : Measurable fun y ↦ (QuotientGroup.mk (a y) : A ⧸ d.range))
    (hbox : VolumeBoxBound ν u)

include hlog hu hι ha hbox in
omit [IsFiniteMeasureOnCompacts da] in
private theorem torusUniform (hd : Function.Injective d) (hΓ : IsClosed (d.range : Set A))
    (hbumps : ∀ U ∈ 𝓝 (1 : A), ∃ (b : A → ℝ) (Φ : C(A ⧸ d.range, ℂ)),
      Continuous b ∧ HasCompactSupport b ∧ (∀ k, 0 ≤ b k) ∧
      IsProbabilityMeasure (bumpMeasure da b) ∧ (∀ᵐ k ∂bumpMeasure da b, k ∈ U) ∧
      HasCompactSupport Φ ∧ ∀ x, Φ (QuotientGroup.mk x) = (periodize d.range b x : ℂ))
    (φ : C(Z, ℂ)) {ψ : W → ℂ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    let f := torusTest (ι := ι) (u := u) j φ ψ
    let S := fun t k ↦ ∫ p, torusSlice D (f t) k p ∂Measure.count.prod dn
    (∀ t, Integrable (torusSlice D (f t) 1) (Measure.count.prod dn)) ∧
    (∃ M : ℝ, ∀ t, ‖S t 1‖ ≤ M) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in 𝓝 (1 : A), ∀ t, ‖S t k - S t 1‖ ≤ ε := by
  intro f S
  let π := (ContinuousLinearMap.fst ℝ W (J → ℝ)).comp j.toContinuousLinearMap
  obtain ⟨r, hr, hp⟩ := torusPerturbation D π φ.continuous hψ hc
  obtain ⟨M, hM, hbound⟩ := torusBox_bound D j L hlog hu hι ha hbox hd hΓ hbumps r
  obtain ⟨C, hC⟩ := hc.isCompact.exists_bound_of_continuousOn hψ.continuousOn
  have hle (t p) : ‖torusSlice D (f t) 1 p‖ ≤ (‖φ‖ * |C|) * torusBox D j r t p := by
    let y := D.pair (d p.1, p.2)
    rw [torusSlice_one]
    change ‖D.w y • (φ (ι y) * ψ (π (u y) - t))‖ ≤ _
    by_cases he : ψ (π (u y) - t) = 0
    · rw [he, mul_zero, smul_zero, norm_zero]
      exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ ↦ (D.pos _).le) _)
    have hb : π (u y) ∈ Metric.closedBall t r := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hr _ he
    rw [torusBox, indicator_of_mem (show (j (u y)).1 ∈ Metric.closedBall t r from hb),
      norm_smul, norm_mul, Real.norm_of_nonneg (D.pos y).le,
      mul_comm (‖φ‖ * |C|)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (φ.norm_coe_le_norm _)
      ((hC _ (subset_closure he)).trans (le_abs_self _)) (norm_nonneg _) (norm_nonneg _))
      (D.pos y).le
  have hi (t) : Integrable (torusSlice D (f t) 1) (Measure.count.prod dn) := by
    have hy : Measurable (fun p : G × N ↦ D.pair (d p.1, p.2)) :=
      D.pair.measurable.comp (((measurable_of_countable d).comp measurable_fst).prodMk
        measurable_snd)
    have hf : Measurable (f t) := (φ.continuous.measurable.comp hι).mul
      (hψ.measurable.comp ((j.continuous.measurable.comp hu).fst.sub measurable_const))
    refine ((hbound t).1.const_mul (‖φ‖ * |C|)).mono' ?_ (Eventually.of_forall (hle t))
    change AEStronglyMeasurable (fun p ↦ torusSlice D (f t) 1 p) _
    simp_rw [torusSlice_one]
    exact ((D.measurable.comp hy).smul (hf.comp hy)).aestronglyMeasurable
  refine ⟨hi, ⟨(‖φ‖ * |C|) * M, fun t ↦ ?_⟩, fun ε hε ↦ ?_⟩
  · refine (norm_integral_le_of_norm_le ((hbound t).1.const_mul (‖φ‖ * |C|))
      (Eventually.of_forall (hle t))).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hbound t).2 (by positivity)
  · let δ := ε / (M + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    filter_upwards [hp δ hδ] with k hk t
    have he (p) : ‖torusSlice D (f t) k p - torusSlice D (f t) 1 p‖ ≤
        δ * torusBox D j r t p := by
      rw [torusSlice_one, torusSlice, ← D.right, ← mul_smul]
      exact hk (D.pair (d p.1, p.2)) t
    have hg := (hbound t).1.const_mul δ
    have hm : Measurable (torusSlice D (f t) k) := by
      have hy : Measurable (fun p : G × N ↦ D.pair (d p.1 * k, (D.conj k).symm p.2)) :=
        D.pair.measurable.comp (((measurable_of_countable d).comp measurable_fst).mul_const k
          |>.prodMk ((D.conj k).symm.measurable.comp measurable_snd))
      have hf : Measurable (f t) := (φ.continuous.measurable.comp hι).mul
        (hψ.measurable.comp ((j.continuous.measurable.comp hu).fst.sub measurable_const))
      exact measurable_const.smul ((D.measurable.comp hy).smul (hf.comp hy))
    have hk' := integrable_of_norm_sub_le hm.aestronglyMeasurable (hi t) hg
      (Eventually.of_forall fun p ↦ by rw [norm_sub_rev]; exact he p)
    dsimp only [S]
    rw [← integral_sub hk' (hi t)]
    refine (norm_integral_le_of_norm_le hg (Eventually.of_forall he)).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left ((hbound t).2.trans (le_add_of_nonneg_right zero_le_one))
      hδ.le).trans_eq (div_mul_cancel₀ _ (by positivity))

variable [T2Space A] [da.IsOpenPosMeasure] {μ : Measure (A ⧸ d.range)} [SigmaFinite μ]
    {R : Type*} [CommGroup R] [TopologicalSpace R]
    (s : Multiplicative (J → ℝ) →ₜ* (A ⧸ d.range)) (hs : ∀ v, L (s v) = v)
    (bdy : R →ₜ* (A ⧸ d.range)) [Fintype (unitaryTorusSelected L s hs bdy)]

include hlog hu hι ha hbox in
set_option maxHeartbeats 600000 in
/-- Remove the identity bump in Proposition 8.4. The smoothed input is
the quotient-test theorem with its Fourier coefficients. The density and
Jacobian come from independent chart and Haar transport data. -/
theorem unitary_torus_partial (hΓ : IsClosed (d.range : Set A))
    (e₀ : G × (A ⧸ d.range) ≃ᵐ A) (hμ : UnitaryTorusCounting d e₀ da μ)
    {T : Type*} {l : Filter T} (t : T → W)
    {ω : Measure Z} {dt : Measure W} (sT : ℕ)
    (e : Additive (L.toMonoidHom.ker →ₜ* Circle) → Z → ℂ)
    (φ : C(Z, ℂ)) (ψ : W → ℂ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hlimit : ∀ (Φ : C(A ⧸ d.range, ℂ)), HasCompactSupport Φ →
      Tendsto (fun z ↦ ∫ y, Φ (QuotientGroup.mk (a y)) *
        (φ (ι y) * ψ ((j (u y)).1 - t z)) ∂ν) l
      (𝓝 ((sT : ℂ) * (∑ χ : unitaryTorusSelected L s hs bdy,
        unitaryTorusFourierCoeff L s hs μ Φ χ.val * (∫ x, φ x * e χ.val x ∂ω)) *
        ∫ v, ψ v ∂dt))) :
    let f := fun w g n ↦
      let y := D.pair (d g, n)
      D.w y • (φ (ι y) * ψ ((j (u y)).1 - w))
    let S := fun w ↦ ∑' g, ∫ n, f w g n ∂dn
    (∀ w g, Integrable (f w g) dn) ∧
    (∀ w, Summable (fun g ↦ ∫ n, f w g n ∂dn)) ∧
    (∃ M : ℝ, ∀ w, ‖S w‖ ≤ M) ∧
    Tendsto (fun z ↦ S (t z)) l
      (𝓝 ((sT : ℂ) * (∑ χ : unitaryTorusSelected L s hs bdy,
        ∫ x, φ x * e χ.val x ∂ω) * ∫ v, ψ v ∂dt)) := by
  intro f S
  have hd := unitary_torus_counting_injective d e₀ hμ
  have hbump := fun U hU ↦ unitary_torus_bump d hΓ e₀ hμ L s hs bdy (U := U) hU
  let g := torusTest (ι := ι) (u := u) j φ ψ
  let B := fun w k ↦ ∫ p, torusSlice D (g w) k p ∂Measure.count.prod dn
  obtain ⟨hi, ⟨M, hM⟩, hu'⟩ := torusUniform D j L hlog hu hι ha hbox hd hΓ
    (fun U hU ↦ by
      obtain ⟨b, Φ, hb, hk, hn, _, _, hp, ha', hΦ, hΦc, he, _⟩ := hbump U hU
      exact ⟨b, ⟨Φ, hΦ⟩, hb, hk, hn, hp, ha', hΦc, he⟩) φ hψ hc
  have heq (w) : B w 1 = S w := by
    dsimp only [B, S]
    rw [integral_prod _ (hi w), integral_countable' (hi w).integral_prod_left]
    simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul,
      torusSlice_one, g, torusTest, f]
  refine ⟨fun w g' ↦ ?_, fun w ↦ ?_, ⟨M, fun w ↦ (heq w) ▸ hM w⟩, ?_⟩
  · simpa only [torusSlice_one, g, torusTest, f] using
      (Measure.ae_count_iff.mp (hi w).prod_right_ae g')
  · simpa only [torusSlice_one, g, torusTest, f] using
      (Summable.of_norm (integrable_count_iff.mp (hi w).integral_prod_left))
  · simp_rw [← heq]
    apply tendsto_of_small_averages (S := fun z ↦ B (t z))
    · intro ε hε
      filter_upwards [hu' ε hε] with k hk z
      exact hk (t z)
    intro U hU
    obtain ⟨b, Φ, hb, hk, hn, _, _, hp, ha', hΦ, hΦc, he, hcoeff⟩ := hbump U hU
    obtain ⟨_, _, h⟩ := torusAverage D j L hlog hu hι ha hbox hd hΓ hb hn hk
      ⟨Φ, hΦ⟩ hΦc he φ hψ hc
    refine ⟨bumpMeasure da b, hp, ha', fun z ↦ (h (t z)).2.1, ?_⟩
    have hlim := hlimit ⟨Φ, hΦ⟩ hΦc
    simp only [ContinuousMap.coe_mk, hcoeff, one_mul] at hlim
    exact hlim.congr (fun z ↦ (h (t z)).2.2.1.symm)

end Partial

end Manin
