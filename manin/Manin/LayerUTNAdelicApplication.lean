import Manin.LayerUTNMeasureComparison
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.NumberTheory.NumberField.Completion
import Mathlib.Topology.Algebra.RestrictedProduct
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.MeasureTheory.Measure.Count

/-! §5, Lemma 5.1, second layer. A unitary induced representation on a
discrete homogeneous space of the adelic group. Its character uses every
finite trace factor and is trivial at infinity. -/

namespace Manin
noncomputable section
open MeasureTheory Filter Topology NumberField IsDedekindDomain
open scoped ENNReal RestrictedProduct InnerProductSpace Classical

section Induction

variable {G : Type*} [Group G] (H : Subgroup G)

/-- A section of the left coset space, normalized at the identity coset. -/
def layerUaRep (x : G ⧸ H) : G := if x = ↑(1 : G) then 1 else x.out

theorem layerUa_rep (x : G ⧸ H) : (↑(layerUaRep H x) : G ⧸ H) = x := by
  unfold layerUaRep
  split
  · exact Eq.symm ‹_›
  · exact Quotient.out_eq x

/-- The change of representative in the formula for left translation. -/
def layerUaTransition (g : G) (x : G ⧸ H) : H :=
  ⟨(layerUaRep H x)⁻¹ * (g * layerUaRep H (g⁻¹ • x)), by
    apply QuotientGroup.eq.mp
    change (↑(layerUaRep H x) : G ⧸ H) =
      g • (↑(layerUaRep H (g⁻¹ • x)) : G ⧸ H)
    rw [layerUa_rep, layerUa_rep, smul_inv_smul]⟩

theorem layerUa_transition_mul (g k : G) (x : G ⧸ H) :
    layerUaTransition H (g*k) x = layerUaTransition H g x * layerUaTransition H k (g⁻¹ • x) := by
  apply Subtype.ext
  simp only [layerUaTransition, Subgroup.coe_mul, mul_inv_rev, mul_smul]
  group

variable {H} (χ : H →* ℂ) (hχ : ∀ h, ‖χ h‖ = 1)

def layerUaShift (hχ : ∀ h, ‖χ h‖ = 1) (g : G) (f : ℓ²(G ⧸ H, ℂ)) : ℓ²(G ⧸ H, ℂ) :=
  ⟨fun x => χ (layerUaTransition H g x) * f (g⁻¹ • x), by
    apply memℓp_gen
    simp only [norm_mul, hχ, one_mul]
    exact ((MulAction.toPerm g⁻¹ : Equiv.Perm (G ⧸ H)).summable_iff
      (f := fun x => ‖f x‖ ^ (2 : ℝ≥0∞).toReal)).mpr
        ((lp.memℓp f).summable (by norm_num))⟩

theorem layerUa_shift_one (f : ℓ²(G ⧸ H, ℂ)) : layerUaShift χ hχ 1 f = f := by
  apply lp.ext
  funext x
  have ht : layerUaTransition H 1 x = 1 := by
    apply Subtype.ext
    simp [layerUaTransition]
  change χ (layerUaTransition H 1 x) * f ((1 : G)⁻¹ • x) = _
  simp [ht]

theorem layerUa_shift_mul (g k : G) (f : ℓ²(G ⧸ H, ℂ)) :
    layerUaShift χ hχ (g*k) f = layerUaShift χ hχ g (layerUaShift χ hχ k f) := by
  apply lp.ext
  funext x
  change χ (layerUaTransition H (g*k) x) * f ((g*k)⁻¹ • x) =
    χ (layerUaTransition H g x) * (χ (layerUaTransition H k (g⁻¹ • x)) * f (k⁻¹ • g⁻¹ • x))
  rw [layerUa_transition_mul, map_mul, mul_inv_rev, mul_smul, mul_assoc]

/-- Unitary induction on the counting-measure space of cosets. -/
def layerUaInduce (χ : H →* ℂ) (hχ : ∀ h, ‖χ h‖ = 1) :
    G →* (ℓ²(G ⧸ H, ℂ) ≃ₗᵢ[ℂ] ℓ²(G ⧸ H, ℂ)) where
  toFun g :=
    { toFun := layerUaShift χ hχ g
      invFun := layerUaShift χ hχ g⁻¹
      left_inv := fun f => by rw [← layerUa_shift_mul, inv_mul_cancel, layerUa_shift_one]
      right_inv := fun f => by rw [← layerUa_shift_mul, mul_inv_cancel, layerUa_shift_one]
      map_add' := fun f k => by
        apply lp.ext
        funext x
        exact mul_add _ _ _
      map_smul' := fun c f => by
        apply lp.ext
        funext x
        exact mul_left_comm _ c _
      norm_map' := fun f => by
        have ht : 0 < (2 : ℝ≥0∞).toReal := by norm_num
        rw [lp.norm_eq_tsum_rpow ht, lp.norm_eq_tsum_rpow ht f]
        change (∑' x, ‖χ (layerUaTransition H g x) * f (g⁻¹ • x)‖ ^ (2 : ℝ≥0∞).toReal) ^ _ = _
        simp only [norm_mul, hχ, one_mul]
        exact congrArg (fun a : ℝ => a ^ (1/(2 : ℝ≥0∞).toReal))
          ((MulAction.toPerm g⁻¹ : Equiv.Perm (G ⧸ H)).tsum_eq
            (fun x => ‖f x‖ ^ (2 : ℝ≥0∞).toReal)) }
  map_one' := LinearIsometryEquiv.ext (layerUa_shift_one χ hχ)
  map_mul' g k := LinearIsometryEquiv.ext (layerUa_shift_mul χ hχ g k)

theorem layerUa_single (g : G) (x : G ⧸ H) (a : ℂ) :
    layerUaInduce χ hχ g (lp.single 2 x a) =
      lp.single 2 (g • x) (χ (layerUaTransition H g (g • x)) * a) := by
  apply lp.ext
  funext y
  change χ (layerUaTransition H g y) * lp.single (E := fun _ => ℂ) 2 x a (g⁻¹ • y) = _
  by_cases hy : y = g • x
  · subst y
    rw [inv_smul_smul, lp.single_apply_self, lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ (mt inv_smul_eq_iff.mp hy), lp.single_apply_ne _ _ _ hy, mul_zero]

def layerUaUnit (H : Subgroup G) : ℓ²(G ⧸ H, ℂ) := lp.single 2 (↑(1 : G) : G ⧸ H) 1

theorem layerUa_unit_norm : ‖layerUaUnit H‖ = 1 := by
  rw [layerUaUnit, lp.norm_single (by norm_num), norm_one]

theorem layerUa_phase {g : G} (hg : g ∈ H) :
    layerUaInduce χ hχ g (layerUaUnit H) = χ ⟨g,hg⟩ • layerUaUnit H := by
  have hfix : g • (↑(1 : G) : G ⧸ H) = ↑(1 : G) := by
    apply QuotientGroup.eq.mpr
    simpa using H.inv_mem hg
  have ht : layerUaTransition H g (↑(1 : G)) = ⟨g,hg⟩ := by
    apply Subtype.ext
    have hi : g⁻¹ • (↑(1 : G) : G ⧸ H) = ↑(1 : G) := inv_smul_eq_iff.mpr hfix.symm
    simp [layerUaTransition, hi, layerUaRep]
  rw [layerUaUnit, layerUa_single, hfix, ht, ← lp.single_smul, smul_eq_mul]

theorem layerUa_orthogonal {g k : G} (hne : g⁻¹*k ∉ H) :
    ⟪layerUaInduce χ hχ g (layerUaUnit H), layerUaInduce χ hχ k (layerUaUnit H)⟫_ℂ = 0 := by
  have h : g • (↑(1 : G) : G ⧸ H) ≠ k • (↑(1 : G) : G ⧸ H) := by
    change (↑(g*1) : G ⧸ H) ≠ ↑(k*1)
    simpa only [mul_one, Ne, QuotientGroup.eq] using hne
  rw [layerUaUnit, layerUa_single, layerUa_single, lp.inner_single_left,
    lp.single_apply_ne _ _ _ h, inner_zero_right]

theorem layerUa_count [MeasurableSpace (G ⧸ H)] [DiscreteMeasurableSpace (G ⧸ H)] (g : G) :
    MeasurePreserving (fun x : G ⧸ H => g • x) Measure.count Measure.count := by
  refine ⟨Measurable.of_discrete, ?_⟩
  ext s hs
  rw [Measure.map_apply Measurable.of_discrete hs, Measure.count_apply hs,
    Measure.count_apply (Measurable.of_discrete hs)]
  rw [Set.encard_preimage_of_bijective (show Function.Bijective (fun x : G ⧸ H => g • x)
    from (MulAction.toPerm g).bijective)]

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem layerUa_discrete (hop : IsOpen (H : Set G)) : DiscreteTopology (G ⧸ H) := by
  apply discreteTopology_iff_singleton_mem_nhds.mpr
  intro x
  apply IsOpen.mem_nhds _ (Set.mem_singleton x)
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  rw [← (QuotientGroup.isQuotientMap_mk H).isOpen_preimage]
  have hs : (QuotientGroup.mk : G → G ⧸ H) ⁻¹' {↑g} = (fun a => g⁻¹*a) ⁻¹' (H : Set G) := by
    ext a
    exact eq_comm.trans QuotientGroup.eq
  rw [hs]
  exact hop.preimage (continuous_const.mul continuous_id)

/-- Approximate by finite sums. The open kernel fixes each basis line
pointwise on a conjugate neighborhood. -/
theorem layerUa_single_nhds
    (hk : ∀ᶠ g in 𝓝 (1 : G), ∃ hg : g ∈ H, χ ⟨g,hg⟩ = 1) :
    ∀ (x : G ⧸ H) (c : ℂ), ∀ᶠ g in 𝓝 (1 : G),
      layerUaInduce χ hχ g (lp.single 2 x c) = lp.single 2 x c := by
    intro x c
    have ht : Tendsto (fun g => (layerUaRep H x)⁻¹ * (g * layerUaRep H x)) (𝓝 1) (𝓝 1) := by
      simpa using (continuous_const.mul (continuous_id.mul continuous_const) :
        Continuous (fun g => (layerUaRep H x)⁻¹ * (g * layerUaRep H x))).tendsto 1
    filter_upwards [ht.eventually hk] with g hg
    obtain ⟨hm,hc⟩ := hg
    have hfix : g • x = x := by
      have he : (↑(layerUaRep H x) : G ⧸ H) = g • (↑(layerUaRep H x) : G ⧸ H) :=
        QuotientGroup.eq.mpr hm
      rwa [layerUa_rep, eq_comm] at he
    have hi : g⁻¹ • x = x := inv_smul_eq_iff.mpr hfix.symm
    have he : layerUaTransition H g x = ⟨_,hm⟩ := by
      apply Subtype.ext
      simp only [layerUaTransition, hi]
    rw [layerUa_single, hfix, he, hc, one_mul]

theorem layerUa_continuous
    (hk : ∀ᶠ g in 𝓝 (1 : G), ∃ hg : g ∈ H, χ ⟨g,hg⟩ = 1) :
    Continuous (fun p : G × ℓ²(G ⧸ H, ℂ) => layerUaInduce χ hχ p.1 p.2) := by
  let R := layerUaInduce χ hχ
  have hs := layerUa_single_nhds χ hχ hk
  rw [continuous_iff_continuousAt]
  rintro ⟨g,f⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have htend : Tendsto (fun s : Finset (G ⧸ H) =>
      ∑ x ∈ s, lp.single (E := fun _ => ℂ) 2 x (f x)) atTop (𝓝 f) :=
    lp.hasSum_single (by norm_num) f
  obtain ⟨s,hsf⟩ := (Metric.tendsto_nhds.mp htend (ε/3) (by positivity)).exists
  let a : ℓ²(G ⧸ H, ℂ) := ∑ x ∈ s, lp.single 2 x (f x)
  have ha : dist a f < ε/3 := hsf
  have ht : Tendsto (fun p : G × ℓ²(G ⧸ H, ℂ) => g⁻¹*p.1) (𝓝 (g,f)) (𝓝 1) := by
    simpa using (continuous_const.mul continuous_fst :
      Continuous (fun p : G × ℓ²(G ⧸ H, ℂ) => g⁻¹*p.1)).tendsto (g,f)
  have hu : ∀ᶠ k in 𝓝 (1 : G), ∀ x ∈ s,
      R k (lp.single 2 x (f x)) = lp.single 2 x (f x) :=
    (eventually_all_finset s).mpr fun x _ => hs x (f x)
  have hv : ∀ᶠ p : G × ℓ²(G ⧸ H, ℂ) in 𝓝 (g,f), dist p.2 f < ε/3 :=
    Metric.tendsto_nhds.mp
      (continuous_snd.tendsto (g,f)) (ε/3) (by positivity)
  filter_upwards [ht.eventually hu,hv] with p hp hp'
  have hfix : R (g⁻¹*p.1) a = a := by
    unfold a
    rw [map_sum]
    exact Finset.sum_congr rfl hp
  have he : R p.1 a = R g a := by
    have hh := congrArg (R g) hfix
    change (R g * R (g⁻¹*p.1)) a = R g a at hh
    rw [← map_mul, mul_inv_cancel_left] at hh
    exact hh
  change dist (R p.1 p.2) (R g f) < ε
  have h₁ := dist_triangle (R p.1 p.2) (R p.1 a) (R g f)
  rw [(R p.1).isometry.dist_eq, he, (R g).isometry.dist_eq] at h₁
  linarith [dist_triangle p.2 f a, dist_comm f a]

end Induction

section Adeles

attribute [local instance] layerUn_locallyCompact
open TopologicalSpace

abbrev LayerUaFin (n : ℕ) (K : Type*) [Field K] [NumberField K] :=
  Πʳ v : HeightOneSpectrum (𝓞 K), [LayerUTN n (v.adicCompletion K), layerUTNSubgroup n v]

/-- Archimedean product times finite restricted product. -/
abbrev LayerUaGroup (n : ℕ) (K : Type*) [Field K] [NumberField K] :=
  ((w : InfinitePlace K) → LayerUTN n w.Completion) × LayerUaFin n K

variable {K : Type*} [Field K] [NumberField K] (n : ℕ)
    (v : HeightOneSpectrum (𝓞 K))

local instance layerUa_openFact : Fact (∀ w : HeightOneSpectrum (𝓞 K),
    IsOpen (layerUTNSubgroup n w : Set (LayerUTN n (w.adicCompletion K)))) :=
  ⟨fun w => layerUn_open w n⟩

local instance layerUa_localCompact : CompactSpace (layerUTNSubgroup n v) :=
  isCompact_iff_compactSpace.mp (layerUn_compact v n)

local instance layerUa_finiteTop : IsTopologicalGroup (LayerUaFin n K) := by
  haveI : ∀ w : HeightOneSpectrum (𝓞 K), IsTopologicalGroup (LayerUTN n (w.adicCompletion K)) :=
    fun _ => inferInstance
  exact RestrictedProduct.isTopologicalGroup (B := layerUTNSubgroup n)
    (fun w : HeightOneSpectrum (𝓞 K) => LayerUTN n (w.adicCompletion K))

local instance layerUa_finiteLC : LocallyCompactSpace (LayerUaFin n K) := by
  haveI : ∀ w : HeightOneSpectrum (𝓞 K), IsTopologicalGroup (LayerUTN n (w.adicCompletion K)) :=
    fun _ => inferInstance
  haveI : ∀ w : HeightOneSpectrum (𝓞 K), LocallyCompactSpace (LayerUTN n (w.adicCompletion K)) :=
    fun w => layerUn_locallyCompact w n
  exact RestrictedProduct.locallyCompactSpace_of_group (B := layerUTNSubgroup n)
    (fun w : HeightOneSpectrum (𝓞 K) => LayerUTN n (w.adicCompletion K))
    (.of_forall fun w => layerUn_compact w n)

theorem layerUa_topological : IsTopologicalGroup (LayerUaGroup n K) := by
  haveI : ∀ w : InfinitePlace K, IsTopologicalGroup (LayerUTN n w.Completion) :=
    fun _ => inferInstance
  infer_instance

theorem layerUa_locallyCompact : LocallyCompactSpace (LayerUaGroup n K) := by
  haveI : ∀ w : InfinitePlace K, LocallyCompactSpace (LayerUTN n w.Completion) :=
    fun w => (show LayerUTN n w.Completion ≃ₜ (LayerUnRoots n 0 → w.Completion)
      from layerUnHomeo n 0 _).isOpenEmbedding.locallyCompactSpace
  infer_instance

def layerUaIntegral (n : ℕ) (K : Type*) [Field K] [NumberField K] : Set (LayerUaFin n K) :=
  {g | ∀ w, g w ∈ layerUTNSubgroup n w}

theorem layerUa_open : IsOpen (layerUaIntegral n K) :=
  RestrictedProduct.isOpen_forall_mem (fun w => layerUn_open w n)

theorem layerUa_compact : IsCompact (layerUaIntegral n K) := by
  have he : Set.range (RestrictedProduct.structureMap
      (fun w : HeightOneSpectrum (𝓞 K) => LayerUTN n (w.adicCompletion K))
      (fun w => layerUTNSubgroup n w) cofinite) = layerUaIntegral n K :=
    RestrictedProduct.range_structureMap _ _
  rw [← he]
  haveI : ∀ w : HeightOneSpectrum (𝓞 K), CompactSpace
      (layerUTNSubgroup n w : Set (LayerUTN n (w.adicCompletion K))) :=
    fun w => isCompact_iff_compactSpace.mp (layerUn_compact w n)
  exact isCompact_range
    (RestrictedProduct.isOpenEmbedding_structureMap (fun w => layerUn_open w n)).continuous

def layerUaBox (n : ℕ) (K : Type*) [Field K] [NumberField K] : PositiveCompacts (LayerUaFin n K) :=
  ⟨⟨_,layerUa_compact n⟩, 1, mem_interior_iff_mem_nhds.mpr
    ((layerUa_open n).mem_nhds fun w => (layerUTNSubgroup n w).one_mem)⟩

local notation "singleAt" => Pi.mulSingle (f := fun w : HeightOneSpectrum (𝓞 K) =>
  LayerUTN n (HeightOneSpectrum.adicCompletion K w))

def layerUaInsert : LayerUTN n (v.adicCompletion K) →* LayerUaFin n K where
  toFun g := ⟨singleAt v g, by
    filter_upwards [eventually_cofinite_ne v] with w hw
    rw [Pi.mulSingle_eq_of_ne hw]
    exact one_mem _⟩
  map_one' := RestrictedProduct.ext _ _ fun w => by
    change singleAt v (1 : LayerUTN n (v.adicCompletion K)) w = (1 : LayerUTN n (w.adicCompletion K))
    simp
  map_mul' g k := RestrictedProduct.ext _ _ fun w => by
    change singleAt v (g*k) w = singleAt v g w * singleAt v k w
    rw [Pi.mulSingle_mul, Pi.mul_apply]

theorem layerUa_insert_self (g : LayerUTN n (v.adicCompletion K)) :
    layerUaInsert n v g v = g := Pi.mulSingle_eq_same
      (f := fun w : HeightOneSpectrum (𝓞 K) => LayerUTN n (w.adicCompletion K)) v g

theorem layerUa_insert_ne (g : LayerUTN n (v.adicCompletion K))
    {w : HeightOneSpectrum (𝓞 K)} (hw : w ≠ v) : layerUaInsert n v g w = 1 :=
  Pi.mulSingle_eq_of_ne (f := fun w : HeightOneSpectrum (𝓞 K) =>
    LayerUTN n (w.adicCompletion K)) hw g

theorem layerUa_insert_continuous : Continuous (layerUaInsert n v) := by
  let S : Set (HeightOneSpectrum (𝓞 K)) := {w | w ≠ v}
  have hS : cofinite ≤ 𝓟 S := le_principal_iff.mpr (eventually_cofinite_ne v)
  let f : LayerUTN n (v.adicCompletion K) →
      Πʳ w : HeightOneSpectrum (𝓞 K), [LayerUTN n (w.adicCompletion K), layerUTNSubgroup n w]_[𝓟 S] :=
    fun g => ⟨layerUaInsert n v g, eventually_principal.mpr fun w hw => by
      rw [layerUa_insert_ne n v g hw]
      exact one_mem _⟩
  have hf : Continuous f := by
    apply RestrictedProduct.continuous_rng_of_principal.mpr
    apply continuous_pi
    intro w
    by_cases hw : w = v
    · subst w
      exact continuous_id.congr fun g => (layerUa_insert_self n v g).symm
    · exact continuous_const.congr fun g => (layerUa_insert_ne n v g hw).symm
  exact (RestrictedProduct.continuous_inclusion hS).comp hf

def layerUaAt : LayerUTN n (v.adicCompletion K) →* LayerUaGroup n K :=
  (1 : LayerUTN n (v.adicCompletion K) →* ((w : InfinitePlace K) → LayerUTN n w.Completion)).prod
    (layerUaInsert n v)

theorem layerUa_at_continuous : Continuous (layerUaAt n v) :=
  continuous_const.prodMk (layerUa_insert_continuous n v)


end Adeles

section Cylinder
open TopologicalSpace

variable {G F : Type*} [Group G] [Group F] [MeasurableSpace G]
  [MeasurableSpace F] [TopologicalSpace F] [IsTopologicalGroup F] [BorelSpace F]
  [SecondCountableTopology F] [LocallyCompactSpace F] [MeasurableMul G] [T2Space F]

/-- Restrict all other factors before projecting. Translation at the free
place then determines the whole marginal from the mass of one box. -/
theorem layerUa_marginal (μ : Measure G) [μ.IsMulLeftInvariant]
    (π : G →* F) (hp : Measurable π) (e : F → G) (he : ∀ x, π (e x) = x)
    (C : Set G) (hc : ∀ x y, e x * y ∈ C ↔ y ∈ C)
    (B : PositiveCompacts F) (hb : μ (π ⁻¹' (B : Set F) ∩ C) ≠ 0)
    (hf : μ (π ⁻¹' (B : Set F) ∩ C) ≠ ∞) :
    (μ.restrict C).map π = μ (π ⁻¹' (B : Set F) ∩ C) • Measure.haarMeasure B := by
  let ν := (μ.restrict C).map π
  have hm (s : Set F) (hs : MeasurableSet s) : ν s = μ (π ⁻¹' s ∩ C) := by
    unfold ν
    rw [Measure.map_apply hp hs, Measure.restrict_apply (hp hs)]
  haveI : ν.IsMulLeftInvariant := by
    apply (forall_measure_preimage_mul_iff ν).mp
    intro x s hs
    rw [hm _ ((measurable_const_mul x) hs), hm _ hs,
      ← measure_preimage_mul μ (e x) (π ⁻¹' s ∩ C)]
    congr 1
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, map_mul, he, hc]
  have hB := hm B B.isCompact.measurableSet
  haveI : ν.IsHaarMeasure :=
    Measure.isHaarMeasure_of_isCompact_nonempty_interior ν B B.isCompact B.interior_nonempty
      (hB.trans_ne hb) (hB.trans_ne hf)
  exact (Measure.haarMeasure_unique ν B).trans (by rw [hB])
end Cylinder

section Entry
open Matrix
variable {n : ℕ} {F : Type*} [Field F] {i j l : Fin n}

theorem layerUa_entry_mul (h : i.val+1 = j.val) (h' : j.val+1 = l.val)
    (g k : LayerUTN n F) :
    layerUM (g*k) i l = layerUM g i l + layerUM k i l + layerUM g i j * layerUM k j l := by
  have he : layerUM (g*k) =
      layerUM g + layerUM k - 1 + (layerUM g - 1)*(layerUM k - 1) := by
    rw [layerUM_mul]
    noncomm_ring
  rw [he, add_apply, sub_apply, add_apply, one_apply_ne (by omega : i ≠ l), sub_zero,
    mul_apply, Finset.sum_eq_single j]
  · rw [sub_apply, sub_apply, one_apply_ne (by omega : i ≠ j),
      one_apply_ne (by omega : j ≠ l), sub_zero, sub_zero]
  · intro a _ ha
    by_cases hi : a.val < i.val + 1
    · rw [layerUM_band g i a hi, zero_mul]
    · rw [layerUM_band k a l (by omega), mul_zero]
  · simp

variable [CharZero F]

theorem layerUa_entry_inv (h : i.val+1 = j.val) (g : LayerUTN n F) :
    layerUM g⁻¹ i j = -layerUM g i j := by
  apply eq_neg_of_add_eq_zero_left
  rw [← layerUTN_entry_add h, inv_mul_cancel, layerUM_one, one_apply_ne (by omega)]

end Entry

section Character
attribute [-instance] NumberField.instNormedFieldValuedAdicCompletion
attribute [local instance] layerUTNChar layerUa_openFact layerUa_localCompact
variable {K : Type*} [Field K] [NumberField K] (n : ℕ)
  (v : HeightOneSpectrum (𝓞 K))

abbrev layerUaI (n : ℕ) : Fin (n+3) := ⟨0, by omega⟩
abbrev layerUaJ (n : ℕ) : Fin (n+3) := ⟨1, by omega⟩
abbrev layerUaL (n : ℕ) : Fin (n+3) := ⟨2, by omega⟩

local notation "i₀" => layerUaI n
local notation "i₁" => layerUaJ n
local notation "i₂" => layerUaL n

/-- Integral first two simple roots at every finite place. The corner
entry, the remaining roots and all infinite factors are unrestricted. -/
def layerUaH (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    Subgroup (LayerUaGroup (n+3) K) where
  carrier := {g | ∀ w, layerUM (g.2 w) (layerUaI n) (layerUaJ n) ∈ w.adicCompletionIntegers K ∧
    layerUM (g.2 w) (layerUaJ n) (layerUaL n) ∈ w.adicCompletionIntegers K}
  one_mem' := by
    intro w
    exact ⟨(layerUTNSubgroup (n+3) w).one_mem _ _,(layerUTNSubgroup (n+3) w).one_mem _ _⟩
  mul_mem' := by
    intro g k hg hk w
    change layerUM (g.2 w*k.2 w) (layerUaI n) (layerUaJ n) ∈ _ ∧
      layerUM (g.2 w*k.2 w) (layerUaJ n) (layerUaL n) ∈ _
    rw [layerUTN_entry_add (by rfl), layerUTN_entry_add (by rfl)]
    exact ⟨add_mem (hg w).1 (hk w).1, add_mem (hg w).2 (hk w).2⟩
  inv_mem' := by
    intro g hg w
    change layerUM (g.2 w)⁻¹ (layerUaI n) (layerUaJ n) ∈ _ ∧
      layerUM (g.2 w)⁻¹ (layerUaJ n) (layerUaL n) ∈ _
    rw [layerUa_entry_inv (by rfl), layerUa_entry_inv (by rfl)]
    exact ⟨neg_mem (hg w).1, neg_mem (hg w).2⟩

theorem layerUa_trivial (x : v.adicCompletion K) (hx : x ∈ v.adicCompletionIntegers K) :
    layerTraceCharacter v x = 1 := by
  simpa only [one_mul] using layer_integral_annihilated v x hx 1 (one_mem _)

def layerUaFactor (g : LayerUaGroup (n+3) K) (w : HeightOneSpectrum (𝓞 K)) : ℂ :=
  layerTraceCharacter w (layerUM (g.2 w) i₀ i₂)

theorem layerUa_factor_one (g : LayerUaGroup (n+3) K) (hg : g.2 v ∈ layerUTNSubgroup (n+3) v) :
    layerUaFactor n g v = 1 := layerUa_trivial v _ (hg i₀ i₂)

theorem layerUa_factor_mul (g k : layerUaH n K) :
    layerUaFactor n (g*k).val v = layerUaFactor n g.val v * layerUaFactor n k.val v := by
  change layerTraceCharacter v (layerUM (g.val.2 v * k.val.2 v) i₀ i₂) = _
  rw [layerUa_entry_mul (j := i₁) rfl rfl, AddChar.map_add_eq_mul,
    layerUa_trivial v _ (mul_mem (g.property v).1 (k.property v).2),
    mul_one, AddChar.map_add_eq_mul]
  rfl

theorem layerUa_multipliable (g : LayerUaGroup (n+3) K) : Multipliable (layerUaFactor n g) := by
  have he : ∀ᶠ w in cofinite, layerUaFactor n g w = 1 :=
    g.2.2.mono fun w hw => layerUa_factor_one n w g hw
  have hf := eventually_cofinite.mp he
  exact multipliable_of_ne_finset_one (s := hf.toFinset) fun w hw =>
    Classical.byContradiction fun h => hw (hf.mem_toFinset.mpr h)

/-- Positive finite trace character on the free corner. -/
def layerUaCharacter (n : ℕ) (K : Type*) [Field K] [NumberField K] : layerUaH n K →* ℂ where
  toFun g := ∏' w, layerUaFactor n g.val w
  map_one' := by
    have he : layerUaFactor n (1 : LayerUaGroup (n+3) K) = fun _ => 1 :=
      funext fun w => layerUa_factor_one n w 1 (one_mem _)
    exact (congrArg (fun f => ∏' w, f w) he).trans tprod_one
  map_mul' g k := by
    rw [show (fun w => layerUaFactor n (g*k).val w) =
      fun w => layerUaFactor n g.val w * layerUaFactor n k.val w from
        funext fun w => layerUa_factor_mul n w g k]
    exact (layerUa_multipliable n g.val).tprod_mul (layerUa_multipliable n k.val)

theorem layerUa_character_norm (g : layerUaH n K) : ‖layerUaCharacter n K g‖ = 1 := by
  change ‖∏' w, layerUaFactor n g.val w‖ = 1
  rw [(layerUa_multipliable n g.val).norm_tprod]
  simp only [layerUaFactor, layer_character_norm, tprod_one]


end Character

/-- A type synonym keeps typeclass search independent of the adelic
description of the indexing set. -/
def LayerUaL2 (X : Type*) : Type _ := ℓ²(X, ℂ)

instance layerUaL2_group (X : Type*) : NormedAddCommGroup (LayerUaL2 X) :=
  inferInstanceAs (NormedAddCommGroup ℓ²(X, ℂ))

instance layerUaL2_inner (X : Type*) : InnerProductSpace ℂ (LayerUaL2 X) :=
  inferInstanceAs (InnerProductSpace ℂ ℓ²(X, ℂ))

instance layerUaL2_complete (X : Type*) : CompleteSpace (LayerUaL2 X) :=
  inferInstanceAs (CompleteSpace ℓ²(X, ℂ))

section Action

attribute [local instance] layerUTNChar layerUc_countable layerUc_groupCountable
  layerUa_finiteTop layerUa_topological

variable {K : Type*} [Field K] [NumberField K] (n : ℕ)
  (v : HeightOneSpectrum (𝓞 K))

local notation "i₀" => layerUaI n
local notation "i₁" => layerUaJ n
local notation "i₂" => layerUaL n

theorem layerUa_kernel (g : LayerUaGroup (n+3) K) (hg : g.2 ∈ layerUaIntegral (n+3) K) :
    ∃ h : g ∈ layerUaH n K, layerUaCharacter n K ⟨g,h⟩ = 1 := by
  refine ⟨fun w => ⟨hg w i₀ i₁,hg w i₁ i₂⟩,?_⟩
  change ∏' w, layerUaFactor n g w = 1
  rw [show layerUaFactor n g = fun _ => 1 from
    funext fun w => layerUa_factor_one n w g (hg w), tprod_one]

theorem layerUa_kernel_nhds :
    ∀ᶠ g in 𝓝 (1 : LayerUaGroup (n+3) K),
      ∃ h : g ∈ layerUaH n K, layerUaCharacter n K ⟨g,h⟩ = 1 := by
  have h : ∀ᶠ g in 𝓝 (1 : LayerUaGroup (n+3) K), g.2 ∈ layerUaIntegral (n+3) K :=
    ((layerUa_open (n+3)).preimage continuous_snd).mem_nhds fun w => (layerUTNSubgroup _ w).one_mem
  exact h.mono (layerUa_kernel n)

theorem layerUa_quotient_discrete : DiscreteTopology (LayerUaGroup (n+3) K ⧸ layerUaH n K) :=
  layerUa_discrete ((layerUaH n K).isOpen_of_mem_nhds
    ((layerUa_kernel_nhds n).mono fun _ h => h.choose))

abbrev LayerUaSpace (n : ℕ) (K : Type*) [Field K] [NumberField K] :=
  LayerUaL2 (LayerUaGroup (n+3) K ⧸ layerUaH n K)

def layerUaAction (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    LayerUaGroup (n+3) K →* (LayerUaSpace n K ≃ₗᵢ[ℂ] LayerUaSpace n K) :=
  layerUaInduce (layerUaCharacter n K) (layerUa_character_norm n)

def layerUaVector (n : ℕ) (K : Type*) [Field K] [NumberField K] : LayerUaSpace n K :=
  layerUaUnit (layerUaH n K)

theorem layerUa_vector_norm : ‖layerUaVector n K‖ = 1 := layerUa_unit_norm

theorem layerUa_action_continuous :
    Continuous (fun p : LayerUaGroup (n+3) K × LayerUaSpace n K =>
      layerUaAction n K p.1 p.2) :=
  layerUa_continuous (layerUaCharacter n K) (layerUa_character_norm n) (layerUa_kernel_nhds n)

theorem layerUa_fixed (g : LayerUaGroup (n+3) K) (hg : g.2 ∈ layerUaIntegral (n+3) K) :
    layerUaAction n K g (layerUaVector n K) = layerUaVector n K := by
  let h := layerUa_kernel n g hg
  have hp := layerUa_phase (layerUaCharacter n K) (layerUa_character_norm n) h.choose
  exact hp.trans ((congrArg (fun z : ℂ => z • layerUaVector n K) h.choose_spec).trans
    (one_smul ℂ (layerUaVector n K)))

theorem layerUa_layer_mem (g : LayerUaGroup (n+3) K)
    (hg : ∀ w, g.2 w ∈ lowerCentralSeries (LayerUTN (n+3) (w.adicCompletion K)) 1) :
    g ∈ layerUaH n K := by
  intro w
  have hb := layerUTN_gle 1 (hg w)
  have hx := hb i₀ i₁ (by change 1 < 2; decide)
  have hy := hb i₁ i₂ (by change 2 < 3; decide)
  rw [Matrix.sub_apply, Matrix.one_apply_ne (by simp [layerUaI,layerUaJ]), sub_zero] at hx
  rw [Matrix.sub_apply, Matrix.one_apply_ne (by simp [layerUaJ,layerUaL]), sub_zero] at hy
  change layerUM (g.2 w) i₀ i₁ = 0 at hx
  change layerUM (g.2 w) i₁ i₂ = 0 at hy
  rw [hx,hy]
  exact ⟨zero_mem _,zero_mem _⟩

/-- Second-layer relation simultaneously in all finite factors. -/
theorem layerUa_layer_phase (g : LayerUaGroup (n+3) K)
    (hg : ∀ w, g.2 w ∈ lowerCentralSeries (LayerUTN (n+3) (w.adicCompletion K)) 1) :
    layerUaAction n K g (layerUaVector n K) =
      (∏' w, layerTraceCharacter w (layerUM (g.2 w) i₀ i₂)) • layerUaVector n K :=
  layerUa_phase (layerUaCharacter n K) (layerUa_character_norm n) (layerUa_layer_mem n g hg)

def layerUaLocal : LayerUTN (n+3) (v.adicCompletion K) →*
    (LayerUaSpace n K ≃ₗᵢ[ℂ] LayerUaSpace n K) :=
  (layerUaAction n K).comp (layerUaAt (n+3) v)

theorem layerUa_local_fixed (g : LayerUTN (n+3) (v.adicCompletion K))
    (hg : g ∈ layerUTNSubgroup (n+3) v) :
    layerUaLocal n v g (layerUaVector n K) = layerUaVector n K := by
  apply layerUa_fixed
  intro w
  change layerUaInsert (n+3) v g w ∈ _
  by_cases hw : w = v
  · subst w
    rwa [layerUa_insert_self]
  rw [layerUa_insert_ne _ _ _ hw]
  exact one_mem _

theorem layerUa_local_phase (g : LayerUTN (n+3) (v.adicCompletion K))
    (hg : g ∈ lowerCentralSeries (LayerUTN (n+3) (v.adicCompletion K)) 1) :
    layerUaLocal n v g (layerUaVector n K) =
      layerTraceCharacter v (layerUM g i₀ i₂) • layerUaVector n K := by
  have hs (w : HeightOneSpectrum (𝓞 K)) :
      layerUaInsert (n+3) v g w ∈ lowerCentralSeries (LayerUTN (n+3) (w.adicCompletion K)) 1 := by
    by_cases hw : w = v
    · subst w
      rwa [layerUa_insert_self]
    rw [layerUa_insert_ne _ _ _ hw]
    exact one_mem _
  have hp := layerUa_layer_phase n (layerUaAt (n+3) v g) hs
  change layerUaLocal n v g _ = (∏' w, layerUaFactor n (layerUaAt (n+3) v g) w) • _ at hp
  have ht : HasProd (layerUaFactor n (layerUaAt (n+3) v g))
      (layerUaFactor n (layerUaAt (n+3) v g) v) := by
    apply hasProd_single
    intro w hw
    apply layerUa_factor_one
    change layerUaInsert (n+3) v g w ∈ _
    rw [layerUa_insert_ne _ _ _ hw]
    exact one_mem _
  rw [ht.tprod_eq] at hp
  change layerUaLocal n v g _ =
    layerTraceCharacter v (layerUM (layerUaInsert (n+3) v g v) i₀ i₂) • _ at hp
  rwa [layerUa_insert_self] at hp

end Action

section Haar

open TopologicalSpace
attribute [local instance] layerUc_countable layerUc_groupCountable layerUn_locallyCompact
  layerUa_finiteTop layerUa_finiteLC layerUa_topological layerUa_locallyCompact
variable {K : Type*} [Field K] [NumberField K] (n : ℕ)
  (v : HeightOneSpectrum (𝓞 K))

abbrev LayerUaArch (n : ℕ) (K : Type*) [Field K] := (w : InfinitePlace K) → LayerUTN n w.Completion

/-- One fixed archimedean box, used as the unit for the infinite-place Haar scale. -/
def layerUaInfinityBox (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    PositiveCompacts (LayerUaArch n K) := by
  haveI : ∀ w : InfinitePlace K, LocallyCompactSpace (LayerUTN n w.Completion) :=
    fun w => (show LayerUTN n w.Completion ≃ₜ (LayerUnRoots n 0 → w.Completion)
      from layerUnHomeo n 0 _).isOpenEmbedding.locallyCompactSpace
  exact Classical.choice inferInstance

def layerUaBad (K : Type*) [Field K] [NumberField K] : Finset (HeightOneSpectrum (𝓞 K)) :=
  layer_different_exceptional_finite.toFinset

def layerUaScale (n : ℕ) (K : Type*) [Field K] [NumberField K] : ℝ≥0∞ :=
  ∏ w ∈ layerUaBad K, layerUtTraceScale w ^ n.choose 2

theorem layerUa_scale_split :
    layerUaScale n K = (∏ w ∈ (layerUaBad K).erase v, layerUtTraceScale w ^ n.choose 2) *
      layerUtTraceScale v ^ n.choose 2 := by
  unfold layerUaScale
  by_cases h : v ∈ layerUaBad K
  · exact (Finset.prod_erase_mul _ _ h).symm
  · have hv : ¬ differentIdeal ℤ (𝓞 K) ≤ v.asIdeal :=
      fun hv => h (Set.Finite.mem_toFinset _ |>.mpr hv)
    rw [Finset.erase_eq_of_not_mem h, layerUtTraceScale_good v hv, one_pow, mul_one]

local instance layerUa_borelGroup : MeasurableSpace (LayerUaGroup n K) := borel _
local instance layerUa_borelGroup_eq : BorelSpace (LayerUaGroup n K) := ⟨rfl⟩
local instance layerUa_borelLocal : MeasurableSpace (LayerUTN n (v.adicCompletion K)) := borel _
local instance layerUa_borelLocal_eq : BorelSpace (LayerUTN n (v.adicCompletion K)) := ⟨rfl⟩
local instance layerUa_borelField : MeasurableSpace (v.adicCompletion K) := borel _
local instance layerUa_borelField_eq : BorelSpace (v.adicCompletion K) := ⟨rfl⟩

def layerUaHaar (n : ℕ) (K : Type*) [Field K] [NumberField K] : Measure (LayerUaGroup n K) :=
  layerUaScale n K • Measure.haarMeasure ((layerUaInfinityBox n K).prod (layerUaBox n K))

theorem layerUa_scale_pos : layerUaScale n K ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun w _ => pow_ne_zero _ (layerUtTraceScale_ne_zero w)

theorem layerUa_scale_finite : layerUaScale n K ≠ ∞ :=
  ENNReal.prod_ne_top fun w _ => ENNReal.pow_ne_top (layerUtTraceScale_ne_top w)

theorem layerUa_haar : (layerUaHaar n K).IsHaarMeasure :=
  Measure.IsHaarMeasure.smul _ (layerUa_scale_pos n) (layerUa_scale_finite n)

theorem layerUa_mass : layerUaHaar n K ((layerUaInfinityBox n K).prod (layerUaBox n K)) =
    layerUaScale n K := by
  rw [layerUaHaar, Measure.smul_apply, Measure.haarMeasure_self, smul_eq_mul, mul_one]

def layerUaOthers : Set (LayerUaGroup n K) :=
  {g | g.1 ∈ layerUaInfinityBox n K ∧ ∀ w, w ≠ v → g.2 w ∈ layerUTNSubgroup n w}

theorem layerUa_others_open_fin :
    IsOpen {g : LayerUaFin n K | ∀ w, w ≠ v → g w ∈ layerUTNSubgroup n w} :=
  RestrictedProduct.isOpen_forall_imp_mem (p := fun w => w ≠ v) (fun w => layerUn_open w n)

theorem layerUa_others (a : LayerUTN n (v.adicCompletion K)) (g : LayerUaGroup n K) :
    layerUaAt n v a * g ∈ layerUaOthers n v ↔ g ∈ layerUaOthers n v := by
  change ((1 : LayerUaArch n K)*g.1 ∈ layerUaInfinityBox n K ∧
    ∀ w, w ≠ v → layerUaInsert n v a w * g.2 w ∈ layerUTNSubgroup n w) ↔ _
  rw [one_mul]
  exact and_congr_right fun _ => forall_congr' fun w => forall_congr' fun hw => by
    rw [layerUa_insert_ne _ _ _ hw, one_mul]

/-- Project to the place v after restricting the remaining factors.
The scalar is the product of all other finite lattice masses. -/
theorem layerUa_haar_projection :
    ((layerUaHaar n K).restrict (layerUaOthers n v)).map (fun g => g.2 v) =
      (∏ w ∈ (layerUaBad K).erase v, layerUtTraceScale w ^ n.choose 2) •
        layerUcEntry n (layerUtTraceHaar v) := by
  let π : LayerUaGroup n K →* LayerUTN n (v.adicCompletion K) :=
    ⟨⟨fun g => g.2 v,rfl⟩,fun _ _ => rfl⟩
  have hp : Measurable π :=
    ((continuous_apply v).comp (RestrictedProduct.continuous_coe.comp continuous_snd)).measurable
  have he : π ⁻¹' (layerUnBox v n : Set (LayerUTN n (v.adicCompletion K))) ∩ layerUaOthers n v =
      ((layerUaInfinityBox n K).prod (layerUaBox n K) : Set (LayerUaGroup n K)) := by
    ext g
    change (g.2 v ∈ layerUTNSubgroup n v ∧ g.1 ∈ layerUaInfinityBox n K ∧
      ∀ w, w ≠ v → g.2 w ∈ layerUTNSubgroup n w) ↔
      g.1 ∈ layerUaInfinityBox n K ∧ ∀ w, g.2 w ∈ layerUTNSubgroup n w
    constructor
    · rintro ⟨hv,hg,h⟩
      exact ⟨hg,fun w => if hw : w = v then hw.symm ▸ hv else h w hw⟩
    · exact fun h => ⟨h.2 v,h.1,fun w _ => h.2 w⟩
  haveI := layerUa_haar (K := K) n
  have hm := layerUa_marginal (layerUaHaar n K) π hp (layerUaAt n v) (layerUa_insert_self n v)
    (layerUaOthers n v) (layerUa_others n v) (layerUnBox v n)
    (by rw [he,layerUa_mass]; exact layerUa_scale_pos n)
    (by rw [he,layerUa_mass]; exact layerUa_scale_finite n)
  rw [he, layerUa_mass, layerUa_scale_split n v, mul_smul, ← layerUc_comparison] at hm
  exact hm

end Haar

section Application
attribute [local instance] layerUTNChar layerUc_countable layerUc_groupCountable
  layerUa_borelLocal layerUa_borelLocal_eq layerUa_topological
variable {K : Type*} [Field K] [NumberField K] (n : ℕ)
  (v : HeightOneSpectrum (𝓞 K))

local notation "i₀" => layerUaI n
local notation "i₁" => layerUaJ n
local notation "i₂" => layerUaL n

def layerUaLeft {G : Type*} [Group G] (H : Subgroup G) (g : G) (x : G ⧸ H) : G ⧸ H :=
  g • x

theorem layerUa_count_preserving (g : LayerUaGroup (n+3) K) :
    letI := borel (LayerUaGroup (n+3) K ⧸ layerUaH n K)
    MeasurePreserving (layerUaLeft (layerUaH n K) g)
      Measure.count Measure.count := by
  letI := borel (LayerUaGroup (n+3) K ⧸ layerUaH n K)
  haveI := layerUa_quotient_discrete (K := K) n
  letI : BorelSpace (LayerUaGroup (n+3) K ⧸ layerUaH n K) := ⟨rfl⟩
  letI : DiscreteMeasurableSpace (LayerUaGroup (n+3) K ⧸ layerUaH n K) :=
    ⟨fun s => (isOpen_discrete s).measurableSet⟩
  exact layerUa_count (H := layerUaH n K) g

theorem layerUa_comp_continuous {G D E : Type*} [Group G] [Group D]
    [TopologicalSpace G] [TopologicalSpace D] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (R : G →* (E ≃ₗᵢ[ℂ] E)) (ι : D →* G)
    (hR : Continuous (fun p : G × E => R p.1 p.2)) (hι : Continuous ι) (f : E) :
    Continuous (fun g => R.comp ι g f) :=
  hR.comp (hι.prodMk (continuous_const (y := f)))

theorem layerUa_local_continuous (f : LayerUaSpace n K) :
    Continuous (fun g => layerUaLocal n v g f) :=
  layerUa_comp_continuous (layerUaAction n K) (layerUaAt (n+3) v)
    (layerUa_action_continuous n) (layerUa_at_continuous (n+3) v) f

theorem layerUa_integrable (μ : Measure (LayerUTN (n+3) (v.adicCompletion K))) [IsFiniteMeasure μ]
    (f : LayerUaSpace n K) : Integrable (fun g => layerUaLocal n v g f) μ :=
  (integrable_const ‖f‖).mono' (layerUa_local_continuous n v f).aestronglyMeasurable
    (.of_forall fun g => ((layerUaLocal n v g).norm_map f).le)

/-- Distinct (0,1) cosets yield disjoint singletons in the induced space.
No restriction on the different is needed for this argument. -/
theorem layerUa_local_orthogonal (g k : LayerUTN (n+3) (v.adicCompletion K))
    (hne : layerUM g i₀ i₁ - layerUM k i₀ i₁ ∉ v.adicCompletionIntegers K) :
    ⟪layerUaLocal n v g (layerUaVector n K), layerUaLocal n v k (layerUaVector n K)⟫_ℂ = 0 := by
  apply layerUa_orthogonal (layerUaCharacter n K) (layerUa_character_norm n)
    (g := layerUaAt (n+3) v g) (k := layerUaAt (n+3) v k)
  rw [← map_inv, ← map_mul]
  intro h
  have hi : layerUM (layerUaInsert (n+3) v (g⁻¹*k) v) i₀ i₁ ∈ v.adicCompletionIntegers K :=
    (h v).1
  rw [layerUa_insert_self, layerUTN_entry_add rfl, layerUa_entry_inv rfl] at hi
  exact hne (by simpa only [neg_add, neg_neg, sub_eq_add_neg] using neg_mem hi)

/-- The local application of #85. The direction and rational map are E₁₂
and g ↦ g₀₁ by layerUTN_entry_function. -/
theorem layerUa_good_contraction (hv : ¬ differentIdeal ℤ (𝓞 K) ≤ v.asIdeal)
    (μ : Measure (LayerUTN (n+3) (v.adicCompletion K))) [IsProbabilityMeasure μ] :
    ‖∫ g, layerUaLocal n v g (layerUaVector n K) ∂μ‖ ^ 2 ≤
      ⨆ u, μ.real {g | layerUM g i₀ i₁ - u ∈ v.adicCompletionIntegers K} := by
  have h := layerUTN_entry_contraction (n := n+3) (p := 0) (i := i₀) (j := i₁) (l := i₂)
    v hv rfl rfl (layerUaLocal n v) (layerUaVector n K)
    (layerUa_local_fixed n v) (layerUa_local_phase n v) μ (layerUa_integrable n v μ _)
  rwa [layerUa_vector_norm, one_pow, one_mul] at h

/-- For this induced representation the same estimate holds at every finite place. -/
theorem layerUa_contraction
    (μ : Measure (LayerUTN (n+3) (v.adicCompletion K))) [IsProbabilityMeasure μ] :
    ‖∫ g, layerUaLocal n v g (layerUaVector n K) ∂μ‖ ^ 2 ≤
      ⨆ u, μ.real {g | layerUM g i₀ i₁ - u ∈ v.adicCompletionIntegers K} := by
  by_cases hv : differentIdeal ℤ (𝓞 K) ≤ v.asIdeal
  · have h := norm_integral_sq_le_coset_sup
      (O := (v.adicCompletionIntegers K).toSubring.toAddSubgroup)
      (f := fun g => layerUM g i₀ i₁) (layerUa_integrable n v μ (layerUaVector n K))
      (fun g => (layerUaLocal n v g).norm_map _) (layerUa_local_orthogonal n v)
    rwa [layerUa_vector_norm, one_pow, one_mul] at h
  exact layerUa_good_contraction n v hv μ

end Application

section Mixing

variable {G E : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem layerUa_mix (ν : Measure G) [IsProbabilityMeasure ν] (g : G)
    (R : G →* (E ≃ₗᵢ[ℂ] E)) (f : E) (hn : ‖f‖ = 1)
    (hfix : ∀ᵐ k ∂ν, R k f = f) (ho : ⟪R g f, f⟫_ℂ = 0)
    (hi : ∀ (μ : Measure G) [IsFiniteMeasure μ], Integrable (fun k => R k f) μ) :
    ‖∫ k, R k f ∂((2 : ℝ≥0∞)⁻¹ • (ν + ν.map (g * ·)))‖ ^ 2 = 1/2 := by
  haveI : IsProbabilityMeasure (ν.map (g * ·)) :=
    isProbabilityMeasure_map (measurable_const_mul g).aemeasurable
  have he : ∫ k, R k f ∂ν = f := by
    rw [integral_congr_ae hfix, integral_const]
    simp
  have he' : ∫ k, R k f ∂ν.map (g * ·) = R g f := by
    rw [integral_map (measurable_const_mul g).aemeasurable (hi (ν.map (g * ·))).1]
    have h : (fun k => R (g*k) f) =ᵐ[ν] fun _ => R g f := by
      filter_upwards [hfix] with k hk
      rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, hk]
    rw [integral_congr_ae h, integral_const]
    simp
  rw [integral_smul_measure, integral_add_measure (hi ν) (hi (ν.map (g * ·))),
    he, he', norm_smul, mul_pow, add_comm f, pow_two ‖R g f + f‖,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho, (R g).norm_map, hn]
  norm_num

end Mixing

section TwoCosets
attribute [local instance] layerUc_countable layerUc_groupCountable layerUn_locallyCompact
  layerUa_borelField layerUa_borelField_eq layerUa_borelLocal layerUa_borelLocal_eq
variable {K : Type*} [Field K] [NumberField K] (n : ℕ)
  (v : HeightOneSpectrum (𝓞 K))

local notation "i₀" => layerUaI n
local notation "i₁" => layerUaJ n
local notation "i₂" => layerUaL n

/-- Restrict the actual trace-scaled measure to the integral subgroup
and divide by the product of the lattice masses. -/
def layerUaLaw : Measure (LayerUTN n (v.adicCompletion K)) :=
  (layerUtTraceScale v ^ n.choose 2)⁻¹ •
    (layerUcEntry n (layerUtTraceHaar v)).restrict (layerUTNSubgroup n v)

theorem layerUa_law_eq : layerUaLaw n v =
    (Measure.haarMeasure (layerUnBox v n)).restrict (layerUTNSubgroup n v) := by
  rw [layerUaLaw, layerUc_comparison, Measure.restrict_smul, smul_smul,
    ENNReal.inv_mul_cancel (pow_ne_zero _ (layerUtTraceScale_ne_zero v))
      (ENNReal.pow_ne_top (layerUtTraceScale_ne_top v)), one_smul]

theorem layerUa_law_probability : IsProbabilityMeasure (layerUaLaw n v) := by
  constructor
  rw [layerUa_law_eq, Measure.restrict_apply_univ]
  exact Measure.haarMeasure_self

attribute [local instance] layerUa_law_probability

def layerUaPair (g : LayerUTN n (v.adicCompletion K)) : Measure (LayerUTN n (v.adicCompletion K)) :=
  (2 : ℝ≥0∞)⁻¹ • (layerUaLaw n v + (layerUaLaw n v).map (g * ·))

theorem layerUa_pair_probability (g : LayerUTN n (v.adicCompletion K)) :
    IsProbabilityMeasure (layerUaPair n v g) := by
  haveI : IsProbabilityMeasure ((layerUaLaw n v).map (g * ·)) :=
    isProbabilityMeasure_map (measurable_const_mul g).aemeasurable
  constructor
  rw [layerUaPair, Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ,
    one_add_one_eq_two, smul_eq_mul, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

theorem layerUa_fixed_ae :
    ∀ᵐ g ∂layerUaLaw (n+3) v,
      layerUaLocal n v g (layerUaVector n K) = layerUaVector n K := by
  rw [layerUa_law_eq]
  exact (ae_restrict_mem (layerUn_open v (n+3)).measurableSet).mono
    (layerUa_local_fixed n v)

/-- Two translates of the normalized compact law give strict contraction.
The resulting squared norm is exactly one half. -/
theorem layerUa_pair_norm (g : LayerUTN (n+3) (v.adicCompletion K))
    (hg : layerUM g i₀ i₁ ∉ v.adicCompletionIntegers K) :
    ‖∫ k, layerUaLocal n v k (layerUaVector n K) ∂layerUaPair (n+3) v g‖ ^ 2 = 1/2 := by
  refine layerUa_mix (layerUaLaw (n+3) v) g (layerUaLocal n v) (layerUaVector n K)
    (layerUa_vector_norm n) (layerUa_fixed_ae n v) ?_ (fun μ _ => layerUa_integrable n v μ _)
  have h := layerUa_local_orthogonal n v g 1
    (by rw [layerUM_one, Matrix.one_apply_ne (by simp [layerUaI,layerUaJ]), sub_zero]; exact hg)
  rw [map_one] at h
  exact h

/-- Nontriviality at each place gives an explicit root direction on
which the preceding law contracts. -/
theorem layerUa_strict :
    ∃ g : LayerUTN (n+3) (v.adicCompletion K),
      IsProbabilityMeasure (layerUaPair (n+3) v g) ∧
      ‖∫ k, layerUaLocal n v k (layerUaVector n K) ∂layerUaPair (n+3) v g‖ ^ 2 = 1/2 := by
  obtain ⟨t,ht⟩ := layer_character_nontrivial v
  let g := layerUM_mk (Matrix.stdBasisMatrix i₀ i₁ t) (layerBand_std i₀ i₁ t le_rfl)
  refine ⟨g,layerUa_pair_probability _ _ g,layerUa_pair_norm n v g ?_⟩
  unfold g
  rw [layerUM_mk_eq,Matrix.add_apply,Matrix.one_apply_ne (by simp [layerUaI,layerUaJ]),
    Matrix.StdBasisMatrix.apply_same,zero_add]
  exact fun h => ht (layerUa_trivial v t h)

end TwoCosets
end
end Manin
