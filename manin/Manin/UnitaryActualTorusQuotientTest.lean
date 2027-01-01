import Manin.UnitaryActualTorusFourier
import Manin.UnitaryActualTorusProduct
import Manin.ProductApprox

/-! §8, Proposition 8.4 (v1 lines 2670–2712). A fixed compact set in the
logarithmic coordinates controls both the open-orbit integral and the
quotient Fourier coefficients. The character separation input is the
point-separation assertion of Pontryagin duality on the compact kernel.
The geometric orbit, boundary extensions and divisor chart are supplied
separately. -/

namespace Manin

open Additive Multiplicative MeasureTheory NumberField Filter Topology Set
open scoped Classical ENNReal

section Density

variable {X : Type*} [CommGroup X] [TopologicalSpace X] [CompactSpace X]

private noncomputable def torusCharacter (χ : X →ₜ* Circle) : C(X, ℂ) :=
  ⟨fun x ↦ (χ x : ℂ), continuous_subtype_val.comp (map_continuous χ)⟩

private theorem torusCharacter_dense (hsep : ∀ x y : X, x ≠ y → ∃ χ : X →ₜ* Circle, χ x ≠ χ y) :
    Dense (Submodule.span ℂ (range (torusCharacter (X := X))) : Set C(X, ℂ)) := by
  let S := range (torusCharacter (X := X))
  have hstar : Algebra.adjoin ℂ S ≤ star (Algebra.adjoin ℂ S) := by
    apply Algebra.adjoin_le
    rintro _ ⟨χ, rfl⟩
    change star (torusCharacter χ) ∈ Algebra.adjoin ℂ S
    have he : star (torusCharacter χ) = torusCharacter χ⁻¹ := by
      ext x
      exact (Circle.coe_inv_eq_conj (χ x)).symm
    rw [he]
    exact Algebra.subset_adjoin (mem_range_self _)
  let B : StarSubalgebra ℂ C(X, ℂ) := ⟨Algebra.adjoin ℂ S, fun h ↦ hstar h⟩
  have hspan : B.toSubalgebra.toSubmodule = Submodule.span ℂ S := by
    change (Algebra.adjoin ℂ S).toSubmodule = _
    apply Algebra.adjoin_eq_span_of_subset
    refine Set.Subset.trans ?_ Submodule.subset_span
    intro g hg
    refine Submonoid.closure_induction (fun _ h ↦ h) ?_ ?_ hg
    · exact ⟨1, by ext x; simp [torusCharacter]⟩
    · rintro _ _ _ _ ⟨χ, rfl⟩ ⟨θ, rfl⟩
      exact ⟨χ * θ, by ext x; exact Circle.coe_mul _ _⟩
  have hB : B.SeparatesPoints := by
    intro x y hxy
    obtain ⟨χ, hχ⟩ := hsep x y hxy
    exact ⟨_, ⟨torusCharacter χ, Algebra.subset_adjoin (s := S) (mem_range_self χ), rfl⟩,
      fun he ↦ hχ (Circle.coe_inj.mp he)⟩
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← hspan]
  exact congrArg (fun A : StarSubalgebra ℂ C(X, ℂ) ↦ A.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints B hB)

end Density

section Slab

variable {Q J : Type*} [CommGroup Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [MeasurableSpace Q] [OpensMeasurableSpace Q] [Fintype J]
    (L : Q →ₜ* Multiplicative (J → ℝ)) (s : Multiplicative (J → ℝ) →ₜ* Q)
    (hs : ∀ u, L (s u) = u) (K : Set (J → ℝ))

/-- Continuous quotient tests supported in a fixed logarithmic slab. -/
private noncomputable def torusSlab : Submodule ℂ C(Q, ℂ) where
  carrier := {f | ∀ x, (L x).toAdd ∉ K → f x = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := fun hf hg x hx ↦ by rw [ContinuousMap.add_apply, hf x hx, hg x hx, add_zero]
  smul_mem' := fun c _ hf x hx ↦ by rw [ContinuousMap.smul_apply, hf x hx, smul_zero]

private noncomputable def slabProduct (g : C(L.toMonoidHom.ker, ℂ))
    (v : (J → ℝ) → ℂ) (hv : Continuous v) (hz : ∀ x, x ∉ K → v x = 0) :
    torusSlab L K :=
  ⟨⟨fun x ↦ g (unitaryTorusNormalize L s hs x) * v (L x).toAdd,
    (g.continuous.comp (map_continuous (unitaryTorusNormalize L s hs))).mul
      (hv.comp (continuous_toAdd.comp (map_continuous L)))⟩,
    fun _ hx ↦ mul_eq_zero_of_right _ (hz _ hx)⟩

variable [CompactSpace L.toMonoidHom.ker] [T2Space Q]

omit [MeasurableSpace Q] [OpensMeasurableSpace Q] [Fintype J] [T2Space Q] in
include hs in
private theorem torusSlab_compact (hK : IsCompact K) :
    IsCompact {x : Q | (L x).toAdd ∈ K} := by
  let f := fun p : L.toMonoidHom.ker × (J → ℝ) ↦ p.1.val * s (ofAdd p.2)
  have hf : Continuous f := (continuous_subtype_val.comp continuous_fst).mul
    ((map_continuous s).comp (continuous_ofAdd.comp continuous_snd))
  have he : f '' (univ ×ˢ K) = {x : Q | (L x).toAdd ∈ K} := by
    ext x
    constructor
    · rintro ⟨⟨a, v⟩, ⟨_, hv⟩, rfl⟩
      change (L (a.val * s (ofAdd v))).toAdd ∈ K
      rw [map_mul, show L a.val = 1 from a.property, one_mul, hs, toAdd_ofAdd]
      exact hv
    · intro hx
      exact ⟨(unitaryTorusNormalize L s hs x, (L x).toAdd), ⟨mem_univ _, hx⟩,
        div_mul_cancel _ _⟩
  rw [← he]
  exact (isCompact_univ.prod hK).image hf

omit [MeasurableSpace Q] [OpensMeasurableSpace Q] [Fintype J] in
/-- Pass from elementary Fourier tests to all continuous tests in one
slab. The two error constants are independent of the approximation. -/
private theorem torusSlab_limit {T : Type*} {l : Filter T}
    (A : T → torusSlab L K →ₗ[ℂ] ℂ) (B : torusSlab L K →ₗ[ℂ] ℂ)
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hA : ∀ t (f : torusSlab L K) δ, 0 ≤ δ → (∀ x, ‖f.val x‖ ≤ δ) → ‖A t f‖ ≤ δ * M)
    (hB : ∀ (f : torusSlab L K) δ, 0 ≤ δ → (∀ x, ‖f.val x‖ ≤ δ) → ‖B f‖ ≤ δ * N)
    (hK : IsCompact K)
    (hsep : ∀ x y : L.toMonoidHom.ker, x ≠ y →
      ∃ χ : L.toMonoidHom.ker →ₜ* Circle, χ x ≠ χ y)
    (hchar : ∀ χ v hv hz, Tendsto (fun t ↦ A t (slabProduct L s hs K (torusCharacter χ) v hv hz))
      l (𝓝 (B (slabProduct L s hs K (torusCharacter χ) v hv hz))))
    (f : torusSlab L K) : Tendsto (fun t ↦ A t f) l (𝓝 (B f)) := by
  have hprod (g : C(L.toMonoidHom.ker, ℂ)) (v : (J → ℝ) → ℂ)
      (hv : Continuous v) (hz : ∀ x, x ∉ K → v x = 0) :
      Tendsto (fun t ↦ A t (slabProduct L s hs K g v hv hz)) l
        (𝓝 (B (slabProduct L s hs K g v hv hz))) := by
    let P : C(L.toMonoidHom.ker, ℂ) →ₗ[ℂ] torusSlab L K :=
      { toFun := fun w ↦ slabProduct L s hs K w v hv hz
        map_add' := fun a b ↦ Subtype.ext (ContinuousMap.ext fun x ↦ add_mul _ _ _)
        map_smul' := fun c a ↦ Subtype.ext (ContinuousMap.ext fun x ↦ mul_assoc _ _ _) }
    have hspan (w : C(L.toMonoidHom.ker, ℂ))
        (hw : w ∈ Submodule.span ℂ (range (torusCharacter (X := L.toMonoidHom.ker)))) :
        Tendsto (fun t ↦ A t (P w)) l (𝓝 (B (P w))) := by
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨χ, rfl⟩ := hx
        exact hchar χ v hv hz
      | zero => simp only [map_zero]; exact tendsto_const_nhds
      | add a b _ _ ha hb => simpa only [map_add] using ha.add hb
      | smul c a _ ha => simpa only [map_smul, smul_eq_mul] using ha.const_mul c
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hv.continuousOn
    let R := |C| + 1
    have hR : 0 < R := by dsimp [R]; positivity
    refine tendsto_of_uniform_approximation hM hN fun δ hδ ↦ ?_
    obtain ⟨w, hd, hw⟩ := Metric.dense_iff.mp (torusCharacter_dense hsep) g (δ / R)
      (div_pos hδ hR)
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hd
    have he (x : Q) : ‖(P g - P w).val x‖ ≤ δ := by
      let a := unitaryTorusNormalize L s hs x
      change ‖g a * v (L x).toAdd - w a * v (L x).toAdd‖ ≤ δ
      by_cases hx : (L x).toAdd ∈ K
      · rw [← sub_mul, norm_mul]
        exact (mul_le_mul (((g - w).norm_coe_le_norm _).trans hd.le)
          ((hC _ hx).trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)))
          (norm_nonneg _) (div_pos hδ hR).le).trans_eq (div_mul_cancel₀ _ hR.ne')
      · simp [hz _ hx, hδ.le]
    refine ⟨_, _, hspan w hw, fun t ↦ ?_, ?_⟩
    · rw [← map_sub]
      exact hA t _ δ hδ.le he
    · rw [← map_sub]
      exact hB _ δ hδ.le he
  let F := fun p : L.toMonoidHom.ker × (J → ℝ) ↦ f.val (p.1.val * s (ofAdd p.2))
  have hF : Continuous F := f.val.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).mul
      ((map_continuous s).comp (continuous_ofAdd.comp continuous_snd)))
  have hz (a : L.toMonoidHom.ker) (v : J → ℝ) (hv : v ∉ K) : F (a, v) = 0 := by
    apply f.property
    rw [map_mul, show L a.val = 1 from a.property, one_mul, hs, toAdd_ofAdd]
    exact hv
  refine tendsto_of_uniform_approximation hM hN fun δ hδ ↦ ?_
  obtain ⟨n, g, v, hg, hv, hzero, he⟩ := exists_product_approximation hF hK hz δ hδ
  let G := fun i ↦ slabProduct L s hs K ⟨g i, hg i⟩ (v i) (hv i) (hzero i)
  have hlim : Tendsto (fun t ↦ A t (∑ i, G i)) l (𝓝 (B (∑ i, G i))) := by
    simp only [map_sum]
    exact tendsto_finset_sum _ fun i _ ↦ hprod _ _ (hv i) (hzero i)
  have hclose (x : Q) : ‖(f - ∑ i, G i).val x‖ ≤ δ := by
    have h := he (unitaryTorusNormalize L s hs x) (L x).toAdd
    have hx : F (unitaryTorusNormalize L s hs x, (L x).toAdd) = f.val x :=
      congrArg f.val (div_mul_cancel _ _)
    rw [hx] at h
    let ev := (ContinuousMap.evalCLM ℂ x).toLinearMap.comp (torusSlab L K).subtype
    change ‖ev (f - ∑ i, G i)‖ ≤ δ
    rw [map_sub ev, map_sum ev]
    exact h
  refine ⟨_, _, hlim, fun t ↦ ?_, ?_⟩
  · rw [← map_sub]
    exact hA t _ δ hδ.le hclose
  · rw [← map_sub]
    exact hB _ δ hδ.le hclose

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

omit [Fintype J] [T2Space Q] in
include hs in
private theorem torusSlab_form (hK : IsCompact K) {q : Y → Q} (hq : Measurable q)
    {w : Y → ℂ} (hw : Measurable w) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ y, ‖w y‖ ≤ C)
    {S : Set Y} (hS : ν S < ∞) (hz : ∀ y, y ∉ S → (L (q y)).toAdd ∉ K ∨ w y = 0) :
    ∃ A : torusSlab L K →ₗ[ℂ] ℂ, (∀ f, A f = ∫ y, f.val (q y) * w y ∂ν) ∧
      ∀ f δ, 0 ≤ δ → (∀ x, ‖f.val x‖ ≤ δ) → ‖A f‖ ≤ δ * (C * ν.real S) := by
  have hzero (f : torusSlab L K) (y : Y) (hy : y ∉ S) : f.val (q y) * w y = 0 :=
    (hz y hy).elim (fun h ↦ mul_eq_zero_of_left (f.property _ h) _)
      (fun h ↦ mul_eq_zero_of_right _ h)
  have hi (f : torusSlab L K) : Integrable (fun y ↦ f.val (q y) * w y) ν := by
    obtain ⟨D, hD⟩ := (torusSlab_compact L s hs K hK).exists_bound_of_continuousOn
      f.val.continuous.continuousOn
    have hmeas := (f.val.continuous.measurable.comp hq).mul hw
    have hfin : IsFiniteMeasure (ν.restrict S) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    refine IntegrableOn.integrable_of_forall_not_mem_eq_zero ?_ (hzero f)
    refine (integrable_const (|D| * C)).mono' hmeas.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : (L (q y)).toAdd ∈ K
    · rw [norm_mul]
      exact mul_le_mul ((hD _ hy).trans (le_abs_self D)) (hb y) (norm_nonneg _) (abs_nonneg _)
    · simp [f.property _ hy, mul_nonneg (abs_nonneg D) hC]
  let A : torusSlab L K →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ ∫ y, f.val (q y) * w y ∂ν
      map_add' := by
        intro f g
        simp only [Submodule.coe_add, ContinuousMap.add_apply, add_mul]
        exact integral_add (hi f) (hi g)
      map_smul' := by
        intro c f
        change (∫ y, c * f.val (q y) * w y ∂ν) = c * ∫ y, f.val (q y) * w y ∂ν
        simp only [mul_assoc, integral_const_mul] }
  refine ⟨A, fun _ ↦ rfl, fun f δ hδ he ↦ ?_⟩
  change ‖∫ y, f.val (q y) * w y ∂ν‖ ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (hzero f), ← mul_assoc]
  exact norm_setIntegral_le_of_norm_le_const hS fun y _ ↦ by
    rw [norm_mul]
    exact mul_le_mul (he _) (hb y) (norm_nonneg _) hδ

variable [MeasurableMul₂ Q] [MeasurableInv Q]
    {dc : Measure L.toMonoidHom.ker} [IsFiniteMeasure dc] {μ : Measure Q}
    (hL : Measurable fun x ↦ (L x).toAdd) (hm : Measurable fun v ↦ s (ofAdd v))
    (hμ : (dc.prod volume).map (unitaryTorusMeasureChart L.toMonoidHom
      (fun v ↦ s (ofAdd v)) (fun v ↦ hs (ofAdd v)) hL hm).symm = μ)

omit [T2Space Q] in
include hμ in
private theorem torusSlab_coeff (hK : IsCompact K)
    (χ : Additive (L.toMonoidHom.ker →ₜ* Circle)) :
    ∃ B : torusSlab L K →ₗ[ℂ] ℂ, (∀ f, B f = unitaryTorusFourierCoeff L s hs μ f.val χ) ∧
      ∀ f δ, 0 ≤ δ → (∀ x, ‖f.val x‖ ≤ δ) →
        ‖B f‖ ≤ δ * (dc.real univ * volume.real K) := by
  let S := {x : Q | (L x).toAdd ∈ K}
  let e := unitaryTorusMeasureChart L.toMonoidHom (fun v ↦ s (ofAdd v))
    (fun v ↦ hs (ofAdd v)) hL hm
  have hS : μ S = dc univ * volume K := by
    rw [← hμ]
    change (dc.prod volume).map e.symm S = _
    rw [Measure.map_apply e.symm.measurable
      (show MeasurableSet S from hL hK.isClosed.measurableSet)]
    have he : e.symm ⁻¹' S = univ ×ˢ K := by
      ext p
      change (L (e.symm p)).toAdd ∈ K ↔ p.1 ∈ univ ∧ p.2 ∈ K
      rw [show (L (e.symm p)).toAdd = p.2 from congrArg Prod.snd (e.apply_symm_apply p)]
      simp
    rw [he, Measure.prod_prod]
  have hfin : μ S < ∞ := by
    rw [hS]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) hK.measure_lt_top
  let w := fun x ↦ (↑((unitaryTorusExtend L s hs χ).toMul x) : ℂ)⁻¹
  have hw : Measurable w :=
    (continuous_subtype_val.comp
      (map_continuous (unitaryTorusExtend L s hs χ).toMul)).measurable.inv
  obtain ⟨B, hB, hbound⟩ := torusSlab_form L s hs K (ν := μ) (q := id) hK measurable_id
    hw zero_le_one (fun x ↦ by simp [w]) hfin (fun _ hx ↦ Or.inl hx)
  refine ⟨B, hB, fun f δ hδ he ↦ ?_⟩
  simpa only [measureReal_def, hS, ENNReal.toReal_mul, one_mul] using hbound f δ hδ he

end Slab

section Smoothing

variable {Q J I P Y : Type*} [CommGroup Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [T2Space Q] [MeasurableSpace Q] [OpensMeasurableSpace Q] [MeasurableMul₂ Q]
    [MeasurableInv Q] [Fintype J] [Fintype I] [Fintype P] [MeasurableSpace Y]
    (L : Q →ₜ* Multiplicative (J → ℝ)) (s : Multiplicative (J → ℝ) →ₜ* Q)
    (hs : ∀ v, L (s v) = v) [CompactSpace L.toMonoidHom.ker]
    [MeasurableMul L.toMonoidHom.ker]
    {ν : Measure Y} {u : Y → I → ℝ} {q : Y → Q} {w : Y → ℂ}
    (j : (I → ℝ) ≃L[ℝ] (P → ℝ) × (J → ℝ))
    (b : (P → ℝ) → (I → ℝ)) (hb : ∀ t, j (b t) = (t, 0))
    (hlog : ∀ y, (L (q y)).toAdd = (j (u y)).2)
    (ψ : (P → ℝ) → ℂ) (hψ : Continuous ψ) (hk : HasCompactSupport ψ)

omit [T2Space Q] [MeasurableMul₂ Q] [MeasurableInv Q] [MeasurableMul L.toMonoidHom.ker] in
include hs hb hlog hψ hk in
private theorem torusSlab_open {K : Set (J → ℝ)} (hK : IsCompact K)
    (hbox : VolumeBoxBound ν u) (hu : Measurable u) (hq : Measurable q)
    (hw : Measurable w) {C : ℝ} (hC : 0 ≤ C) (hwC : ∀ y, ‖w y‖ ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ A : (P → ℝ) → torusSlab L K →ₗ[ℂ] ℂ,
      (∀ t f, A t f = ∫ y, f.val (q y) * (w y * ψ ((j (u y)).1 - t)) ∂ν) ∧
      ∀ t f δ, 0 ≤ δ → (∀ x, ‖f.val x‖ ≤ δ) → ‖A t f‖ ≤ δ * M := by
  obtain ⟨D, hD⟩ := hk.isCompact.exists_bound_of_continuousOn hψ.continuousOn
  have hψD (x) : ‖ψ x‖ ≤ |D| := by
    by_cases hx : ψ x = 0
    · simp [hx]
    · exact (hD x (subset_closure hx)).trans (le_abs_self D)
  have hc := j.toHomeomorph.isCompact_preimage.mpr (hk.isCompact.prod hK)
  obtain ⟨r, hr⟩ := hc.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨m, hm, hvol⟩ := hbox r
  let S := fun t ↦ u ⁻¹' Metric.closedBall (b t) r
  let W := fun t y ↦ w y * ψ ((j (u y)).1 - t)
  have hz (t y) (hy : y ∉ S t) : (L (q y)).toAdd ∉ K ∨ W t y = 0 := by
    by_cases hv : ψ ((j (u y)).1 - t) = 0
    · exact Or.inr (mul_eq_zero_of_right _ hv)
    left
    intro hx
    apply hy
    change u y ∈ Metric.closedBall (b t) r
    rw [Metric.mem_closedBall, dist_eq_norm]
    apply hr
    change j (u y - b t) ∈ tsupport ψ ×ˢ K
    rw [map_sub, hb]
    exact ⟨subset_closure hv, by simpa only [Prod.snd_sub, sub_zero, hlog] using hx⟩
  have hW (t) : Measurable (W t) := hw.mul (hψ.measurable.comp
    ((j.continuous.measurable.comp hu).fst.sub measurable_const))
  have hbound (t y) : ‖W t y‖ ≤ C * |D| := by
    rw [norm_mul]
    exact mul_le_mul (hwC _) (hψD _) (norm_nonneg _) hC
  have ht (t) := torusSlab_form L s hs K (ν := ν) hK hq (hW t)
    (mul_nonneg hC (abs_nonneg D)) (hbound t) ((hvol (b t)).trans_lt hm.lt_top) (hz t)
  choose A hA ha using ht
  refine ⟨C * |D| * m.toReal, by positivity, A, hA, fun t f δ hδ he ↦ ?_⟩
  exact (ha t f δ hδ he).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono hm (hvol (b t))) (mul_nonneg hC (abs_nonneg D))) hδ)

include hψ hk in
private theorem torusSlab_box_test {v : (J → ℝ) → ℂ} (hv : Continuous v)
    (hkv : HasCompactSupport v) {iT : ℕ} {dt : Measure (P → ℝ)} [SFinite dt]
    (hjac : volume.map j = ENNReal.ofReal (iT : ℝ) • dt.prod volume) :
    let g := fun x ↦ ψ (j x).1 * v (j x).2
    Continuous g ∧ HasCompactSupport g ∧
      (∫ x, g x) = (iT : ℂ) * (∫ t, ψ t ∂dt) * ∫ z, v z := by
  intro g
  have hcont : Continuous g :=
    (hψ.comp j.continuous.fst).mul (hv.comp j.continuous.snd)
  refine ⟨hcont, HasCompactSupport.of_support_subset_isCompact
    (j.toHomeomorph.isCompact_preimage.mpr (hk.isCompact.prod hkv.isCompact)) ?_, ?_⟩
  · intro x hx
    exact ⟨subset_closure fun he ↦ hx (mul_eq_zero_of_left he _),
      subset_closure fun he ↦ hx (mul_eq_zero_of_right _ he)⟩
  · have he := integral_map j.continuous.measurable.aemeasurable
      ((hψ.comp continuous_fst).mul (hv.comp continuous_snd)).aestronglyMeasurable
      (μ := volume)
    rw [hjac, integral_smul_measure] at he
    simp only [Function.comp_apply] at he
    rw [integral_prod_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _),
      Complex.real_smul, Complex.ofReal_natCast, ← mul_assoc] at he
    exact he.symm

end Smoothing

section Quotient

variable {F : Type} [Field F] [NumberField F]
    {I : Type} [Fintype I] [DecidableEq I] (K : I → Type)
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] [∀ i, Algebra F (K i)]
    {A G J P : Type*} [CommGroup G] [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Fintype J] [Fintype P] (d : G →* A) (q : (∀ i, NarrowIdele (K i)) →ₜ* A)
    (hq : UnitaryBoundaryDiagonal K ≤ d.range.comap q.toMonoidHom)
    (L : (A ⧸ d.range) →ₜ* Multiplicative (J → ℝ))
    (s : Multiplicative (J → ℝ) →ₜ* (A ⧸ d.range)) (hs : ∀ v, L (s v) = v)
    [T2Space (A ⧸ d.range)] [MeasurableSpace A]
    [OpensMeasurableSpace (A ⧸ d.range)] [MeasurableMul₂ (A ⧸ d.range)]
    [MeasurableInv (A ⧸ d.range)] [CompactSpace L.toMonoidHom.ker]
    [MeasurableMul L.toMonoidHom.ker]
    {dc : Measure L.toMonoidHom.ker} [IsFiniteMeasure dc] [dc.IsMulLeftInvariant]
    {μ : Measure (A ⧸ d.range)}
    {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] [TopologicalSpace Z]
    [OpensMeasurableSpace Z] [CompactSpace Z] {ν : Measure Y} {ω : Measure Z}
    [IsFiniteMeasure ω] {u : Y → I → ℝ} {ι : Y → Z} {a : Y → A}
    {ρ : ℝ} {iT sT : ℕ} {dt : Measure (P → ℝ)} [SFinite dt]

/-- Smooth the open-orbit test by an arbitrary compactly supported
function on the class group. The norm-one orthogonality and the
boundary Jacobian use the same invariant logarithmic coordinates.
The orbit maps, height identity, boundary extensions and local
presentations must be supplied for this particular compactification. -/
theorem unitary_torus_quotient_test
    {Ω : Type*} {X : Ω → Type*} [∀ v, TopologicalSpace (X v)]
    [∀ v, CompactSpace (X v)] [∀ v, T2Space (X v)]
    (p : ∀ v, C(Z, X v)) (hp : ∀ x y, x ≠ y → ∃ v, p v x ≠ p v y)
    (hz : ∀ i, UnitaryVoight (K i)) (hk : UnitaryKato)
    (harch : ∀ i t,
      let x : A ⧸ d.range := QuotientGroup.mk (q (Pi.mulSingle i (unitaryArch (K i) t)))
      s (L x) = x)
    (hu : Measurable u) (hι : Measurable ι)
    (ha : Measurable fun y ↦ (QuotientGroup.mk (a y) : A ⧸ d.range))
    (hL : Measurable fun x ↦ (L x).toAdd) (hm : Measurable fun v ↦ s (ofAdd v))
    (hμ : (dc.prod volume).map (unitaryTorusMeasureChart L.toMonoidHom
      (fun v ↦ s (ofAdd v)) (fun v ↦ hs (ofAdd v)) hL hm).symm = μ)
    (hscale : (iT : ℂ) * ρ = (sT : ℂ) * dc.real univ)
    (hsep : ∀ x y : L.toMonoidHom.ker, x ≠ y →
      ∃ χ : L.toMonoidHom.ker →ₜ* Circle, χ x ≠ χ y)
    (j : (I → ℝ) ≃L[ℝ] (P → ℝ) × (J → ℝ))
    (hjac : volume.map j = ENNReal.ofReal (iT : ℝ) • dt.prod volume)
    (hlog : ∀ y, (L (QuotientGroup.mk (a y))).toAdd = (j (u y)).2)
    {T : Type*} {l : Filter T} (t : T → P → ℝ)
    (ht : Tendsto (fun z ↦ j.symm (t z, 0)) l atTop)
    [Fintype (unitaryTorusSelected L s hs (R := UnitaryBoundaryClass K)
      (unitaryBoundaryClassMap K d q hq))]
    (e : Additive (L.toMonoidHom.ker →ₜ* Circle) → Z → ℂ)
    (he : ∀ χ ∈ unitaryTorusSelected L s hs (R := UnitaryBoundaryClass K)
      (unitaryBoundaryClassMap K d q hq),
      Measurable (e χ) ∧ ∀ z, ‖e χ z‖ ≤ 1)
    (h : ∀ χ φ, φ ∈ coordinateProducts p →
      UnitaryTorusPresentation (F := F) K d q hq L s hs χ ν u ι a ρ ω (e χ) φ)
    (φ : C(Z, ℂ)) (ψ : (P → ℝ) → ℂ) (hψ : Continuous ψ) (hkψ : HasCompactSupport ψ)
    (Φ : C(A ⧸ d.range, ℂ)) (hΦ : HasCompactSupport Φ) :
    Tendsto (fun z ↦ ∫ y, Φ (QuotientGroup.mk (a y)) *
        (φ (ι y) * ψ ((j (u y)).1 - t z)) ∂ν) l
      (𝓝 ((sT : ℂ) * (∑ χ : unitaryTorusSelected L s hs (R := UnitaryBoundaryClass K)
      (unitaryBoundaryClassMap K d q hq),
        unitaryTorusFourierCoeff L s hs μ Φ χ.val * (∫ x, φ x * e χ.val x ∂ω)) *
        ∫ v, ψ v ∂dt)) := by
  let D := unitaryTorusSelected L s hs (R := UnitaryBoundaryClass K)
    (unitaryBoundaryClassMap K d q hq)
  let b := fun v : P → ℝ ↦ j.symm (v, 0)
  have hb (v) : j (b v) = (v, 0) := j.apply_symm_apply _
  let K₀ := (fun x ↦ (L x).toAdd) '' tsupport Φ
  have hK : IsCompact K₀ := hΦ.isCompact.image (continuous_toAdd.comp (map_continuous L))
  let f : torusSlab L K₀ := ⟨Φ, fun x hx ↦ by
    by_contra hne
    exact hx ⟨x, subset_closure hne, rfl⟩⟩
  have hphase (χ) : Measurable (unitaryTorusPhase d L s hs χ a) :=
    (continuous_subtype_val.comp
      (map_continuous (unitaryTorusExtend L s hs χ).toMul)).measurable.comp ha
  have hbox := (unitary_torus_product (F := F) K d q hq L s hs 0 hz hk harch hu hι
    (hphase 0) (h 0 1 (coordinateProducts_one p))).1
  obtain ⟨M, hM, A₀, hA, hbound⟩ := torusSlab_open L s hs j b hb hlog ψ hψ hkψ
    hK hbox hu ha (φ.continuous.measurable.comp hι) (norm_nonneg φ) (fun _ ↦ φ.norm_coe_le_norm _)
  choose B hB hcoeff using fun χ : D ↦ torusSlab_coeff L s hs K₀ hL hm hμ hK χ.val
  let c := fun χ : D ↦ ∫ x, φ x * e χ.val x ∂ω
  let R := ∫ v, ψ v ∂dt
  let B₀ : torusSlab L K₀ →ₗ[ℂ] ℂ :=
    { toFun := fun g ↦ (sT : ℂ) * (∑ χ : D, B χ g * c χ) * R
      map_add' := by
        intro g w
        simp only [map_add, add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := by
        intro z g
        simp only [map_smul, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply]
        ring }
  let N := ‖(sT : ℂ)‖ * (∑ χ : D, dc.real univ * volume.real K₀ * ‖c χ‖) * ‖R‖
  have hN : 0 ≤ N := by
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) (norm_nonneg _)))
      (norm_nonneg _)
  have hB₀ (g : torusSlab L K₀) (δ : ℝ) (hδ : 0 ≤ δ) (hg : ∀ x, ‖g.val x‖ ≤ δ) :
      ‖B₀ g‖ ≤ δ * N := by
    change ‖(sT : ℂ) * (∑ χ : D, B χ g * c χ) * R‖ ≤ _
    rw [norm_mul, norm_mul, show δ * N = ‖(sT : ℂ)‖ *
      (∑ χ : D, δ * (dc.real univ * volume.real K₀) * ‖c χ‖) * ‖R‖ by
        simp only [N, mul_assoc, ← Finset.mul_sum]; ring]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ ↦ ?_)) (norm_nonneg _)) (norm_nonneg _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hcoeff χ g δ hδ hg) (norm_nonneg _)
  have hchar (χ : L.toMonoidHom.ker →ₜ* Circle) (v : (J → ℝ) → ℂ) (hv : Continuous v)
      (hzero : ∀ x, x ∉ K₀ → v x = 0) :
      Tendsto (fun z ↦ A₀ (t z) (slabProduct L s hs K₀ (torusCharacter χ) v hv hzero)) l
        (𝓝 (B₀ (slabProduct L s hs K₀ (torusCharacter χ) v hv hzero))) := by
    let θ := ofMul χ
    let g := slabProduct L s hs K₀ (torusCharacter χ) v hv hzero
    have hkv := HasCompactSupport.intro' hK hK.isClosed hzero
    obtain ⟨hc, hkc, hint⟩ := torusSlab_box_test j ψ hψ hkψ hv hkv hjac
    obtain ⟨_, _, hlim⟩ := unitary_torus_box (F := F) K d q hq L s hs θ p hp hz hk harch hu
      hι (hphase θ) (he θ) (h θ) _ hc hkc
    have hlim' := (hlim φ).2.comp ht
    have hleft (z) : A₀ (t z) g = ∫ y, φ (ι y) * unitaryTorusPhase d L s hs θ a y *
        (ψ (j (u y - b (t z))).1 * v (j (u y - b (t z))).2) ∂ν := by
      rw [hA]
      apply integral_congr_ae
      filter_upwards with y
      rw [map_sub, hb]
      change (χ (unitaryTorusNormalize L s hs (QuotientGroup.mk (a y))) : ℂ) *
        v (L (QuotientGroup.mk (a y))).toAdd * (φ (ι y) * ψ _) =
        φ (ι y) * (χ (unitaryTorusNormalize L s hs (QuotientGroup.mk (a y))) : ℂ) *
          (ψ ((j (u y)).1 - t z) * v ((j (u y)).2 - 0))
      rw [sub_zero, hlog]
      ac_rfl
    have hright : B₀ g = if θ ∈ D then (ρ : ℂ) * (∫ x, φ x * e θ x ∂ω) *
        ((iT : ℂ) * R * ∫ z, v z) else 0 := by
      change (sT : ℂ) * (∑ η : D, B η g * c η) * R = _
      have hval (η : D) : B η g = if η.val = θ then (dc.real univ : ℂ) * ∫ z, v z else 0 := by
        rw [hB]
        exact unitary_torus_fourier_coeff L s hs hL hm hμ θ η.val v
      simp only [hval]
      by_cases hθ : θ ∈ D
      · rw [if_pos hθ, Finset.sum_eq_single (⟨θ, hθ⟩ : D)]
        · rw [if_pos rfl, ← mul_assoc, ← mul_assoc, ← hscale]
          dsimp only [c]
          ring
        · intro η _ hne
          rw [if_neg (fun heq ↦ hne (Subtype.ext heq)), zero_mul]
        · simp
      · rw [if_neg hθ, Finset.sum_eq_zero, mul_zero, zero_mul]
        intro η _
        rw [if_neg (show η.val ≠ θ from fun heq ↦ hθ (heq ▸ η.property)), zero_mul]
    rw [hint] at hlim'
    change Tendsto (fun z ↦ A₀ (t z) g) l (𝓝 (B₀ g))
    rw [hright]
    exact hlim'.congr (fun z ↦ (hleft z).symm)
  have hl := torusSlab_limit L s hs K₀ (fun z ↦ A₀ (t z)) B₀ hM hN
    (fun z ↦ hbound (t z)) hB₀ hK hsep hchar f
  simp only [hA, B₀, hB, f, c, R] at hl
  exact hl

/-- The counting quotient of Lemma 7.1 supplies the norm-one Haar
factor and the exact scalar in the smoothed formula. The index in
the Jacobian is the index of the same Picard sublattice. Character
separation on the compact abelian kernel is a Pontryagin duality
input. The geometric comparison of the selected evaluations with
the Brauer group is separate. -/
theorem unitary_torus_quotient_measure
    {M B : Type*} [AddCommGroup M] [AddCommGroup B]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    (ev : M → A →ₜ* NarrowIdele F) (b : Basis J ℤ M) (r : M → G →* Fˣ)
    (hd : ∀ m x, ev m (d x) = narrowDiagonal F (r m x))
    (s : Multiplicative (J → ℝ) →ₜ* (A ⧸ d.range))
    (hs : ∀ v, unitaryTorusClassLog ev b d r hd (s v) = v)
    [MeasurableMul (unitaryTorusClassLog ev b d r hd).toMonoidHom.ker]
    (n : ℕ) (e₀ : G × (A ⧸ d.range) ≃ᵐ A)
    {ω₀ ω₁ ω₂ : Measure A} {μ₀ : Measure (A ⧸ d.range)}
    [SigmaFinite μ] [SigmaFinite μ₀] [μ.IsMulLeftInvariant]
    (hρ : 0 < ρ)
    (hω₁ : ω₁ = ENNReal.ofReal (Real.sqrt |(discr F : ℝ)| ^ n)⁻¹ • ω₀)
    (hω₂ : ω₂ = ENNReal.ofReal (Real.sqrt |(discr F : ℝ)| ^ n * ρ)⁻¹ • ω₀)
    (hμ₁ : UnitaryTorusCounting d e₀ ω₁ μ) (hμ₂ : UnitaryTorusCounting d e₀ ω₂ μ₀)
    (hcomp : UnitaryTorusLOYY (UnitaryTorusNormOne ev b) d)
    (hL : Measurable fun x ↦ (unitaryTorusClassLog ev b d r hd x).toAdd)
    (hm : Measurable fun v ↦ s (ofAdd v))
    {τ : Measure (unitaryTorusClassLog ev b d r hd).toMonoidHom.ker} [IsFiniteMeasure τ]
    (hcan : UnitaryTorusCanonical (unitaryTorusClassLog ev b d r hd).toMonoidHom
      (fun v ↦ s (ofAdd v)) (fun v ↦ hs (ofAdd v)) μ₀ τ)
    {H S : Type*} [Finite H] [Nonempty H] [Finite S] [Nonempty S]
    (Λ : AddSubgroup B) (hindex : (B ⧸ Λ) ≃ H)
    (hOno : UnitaryTorusOno (unitaryTorusClassLog ev b d r hd).toMonoidHom τ H S)
    {Ω : Type*} {X : Ω → Type*} [∀ v, TopologicalSpace (X v)]
    [∀ v, CompactSpace (X v)] [∀ v, T2Space (X v)]
    (p : ∀ v, C(Z, X v)) (hp : ∀ x y, x ≠ y → ∃ v, p v x ≠ p v y)
    (hz : ∀ i, UnitaryVoight (K i)) (hk : UnitaryKato)
    (harch : ∀ i t,
      let x : A ⧸ d.range := QuotientGroup.mk (q (Pi.mulSingle i (unitaryArch (K i) t)))
      s (unitaryTorusClassLog ev b d r hd x) = x)
    (hu : Measurable u) (hι : Measurable ι)
    (ha : Measurable fun y ↦ (QuotientGroup.mk (a y) : A ⧸ d.range))
    (hsep : ∀ x y : (unitaryTorusClassLog ev b d r hd).toMonoidHom.ker, x ≠ y →
      ∃ χ : (unitaryTorusClassLog ev b d r hd).toMonoidHom.ker →ₜ* Circle, χ x ≠ χ y)
    (j : (I → ℝ) ≃L[ℝ] (P → ℝ) × (J → ℝ))
    (hjac : volume.map j = ENNReal.ofReal (Λ.index : ℝ) • dt.prod volume)
    (hlog : ∀ y, (unitaryTorusClassLog ev b d r hd (QuotientGroup.mk (a y))).toAdd =
      (j (u y)).2)
    {T : Type*} {l : Filter T} (t : T → P → ℝ)
    (ht : Tendsto (fun z ↦ j.symm (t z, 0)) l atTop)
    [Fintype (unitaryTorusSelected (unitaryTorusClassLog ev b d r hd) s hs
      (R := UnitaryBoundaryClass K) (unitaryBoundaryClassMap K d q hq))]
    (e : Additive ((unitaryTorusClassLog ev b d r hd).toMonoidHom.ker →ₜ* Circle) → Z → ℂ)
    (he : ∀ χ ∈ unitaryTorusSelected (unitaryTorusClassLog ev b d r hd) s hs
      (R := UnitaryBoundaryClass K) (unitaryBoundaryClassMap K d q hq),
      Measurable (e χ) ∧ ∀ z, ‖e χ z‖ ≤ 1)
    (h : ∀ χ φ, φ ∈ coordinateProducts p →
      UnitaryTorusPresentation (F := F) K d q hq (unitaryTorusClassLog ev b d r hd) s hs χ
        ν u ι a ρ ω (e χ) φ)
    (φ : C(Z, ℂ)) (ψ : (P → ℝ) → ℂ) (hψ : Continuous ψ) (hkψ : HasCompactSupport ψ)
    (Φ : C(A ⧸ d.range, ℂ)) (hΦ : HasCompactSupport Φ) :
    Tendsto (fun z ↦ ∫ y, Φ (QuotientGroup.mk (a y)) *
        (φ (ι y) * ψ ((j (u y)).1 - t z)) ∂ν) l
      (𝓝 ((Nat.card S : ℂ) * (∑ χ : unitaryTorusSelected (unitaryTorusClassLog ev b d r hd) s hs
        (R := UnitaryBoundaryClass K) (unitaryBoundaryClassMap K d q hq),
        unitaryTorusFourierCoeff (unitaryTorusClassLog ev b d r hd) s hs μ Φ χ.val *
          (∫ x, φ x * e χ.val x ∂ω)) *
        ∫ v, ψ v ∂dt)) := by
  obtain ⟨hc, dc, hfin, hhaar, _, hscale, hμ⟩ :=
    unitary_torus_fourier_measure ev b d r hd n e₀ hρ hω₁ hω₂ hμ₁ hμ₂ hcomp
      s hs hL hm hcan Λ hindex hOno
  letI := hc
  letI := hfin
  letI := hhaar
  exact unitary_torus_quotient_test (F := F) K d q hq (unitaryTorusClassLog ev b d r hd)
    s hs p hp hz hk harch hu hι ha hL hm hμ hscale hsep j hjac hlog t ht e he h φ ψ hψ hkψ Φ hΦ

end Quotient

end Manin
