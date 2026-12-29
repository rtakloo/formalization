import HilbertTTCuspContinuity
import HilbertHarmonicTwistSummands

/-! §24, v1 lines 5416–5438. Passage to the closed cuspidal span.
On a compact part of the group, integration over the unipotent
quotient has bounded multiplicity after projection. This gives
continuity of averaging from quotient L² to local L¹. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open scoped Classical ENNReal Pointwise
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

theorem tt_left_compact_bound {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ] [Countable Γ]
    (μ : Measure G) [μ.IsMulLeftInvariant] {K : Set G} (hk : IsCompact K) :
    ∃ N : ℕ, ∀ B : Set (G ⧸ Γ), MeasurableSet B →
      μ (leftProjection Γ ⁻¹' B ∩ K) ≤ (N:ℝ≥0∞) * leftVolume Γ μ B := by
  choose U hu ho hi using leftProjection_chart Γ
  obtain ⟨t,ht⟩ := hk.elim_finite_subcover U ho fun x _ => Set.mem_iUnion.mpr ⟨x,hu x⟩
  refine ⟨t.card,fun B hb => ?_⟩
  let V := fun i => leftProjection Γ ⁻¹' B ∩ U i
  have he : leftProjection Γ ⁻¹' B ∩ K ⊆ ⋃ i ∈ t, V i := by
    intro x hx
    obtain ⟨i,hit,hxi⟩ := Set.mem_iUnion₂.mp (ht hx.2)
    exact Set.mem_iUnion₂.mpr ⟨i,hit,hx.1,hxi⟩
  refine (measure_mono he).trans ((measure_biUnion_finset_le t V).trans ?_)
  have h (i) : μ (V i) ≤ leftVolume Γ μ B := by
    rw [← leftVolume_chart Γ μ (show MeasurableSet (V i) from
      (leftProjection_measurable Γ hb).inter (ho i).measurableSet)
      ((hi i).mono Set.inter_subset_right)]
    exact measure_mono (Set.image_subset_iff.mpr Set.inter_subset_left)
  simpa using (Finset.sum_le_sum (s:=t) (fun i _ => h i))

/- Pullback followed by averaging defines a bounded map on L² classes
on every chart with bounded pushforward density. -/
theorem tt_average_operator {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (ρ : Measure Z)
    (p : X × Y → Z) (hp : Measurable p) {N : ℕ}
    (h : (μ.prod ν).map p ≤ (N:ℝ≥0∞) • ρ) :
    ∃ L : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 1 μ, ∀ u, ⇑(L u) =ᵐ[μ] fun x => ∫ y, u (p (x,y)) ∂ν := by
  let τ := μ.prod ν
  have hq : Measure.QuasiMeasurePreserving p τ ρ :=
    ⟨hp,Measure.absolutelyContinuous_of_le_smul h⟩
  let f := fun (u : Lp ℂ 2 ρ) => (⇑u) ∘ p
  have hi (u : Lp ℂ 2 ρ) : Integrable (f u) (μ.prod ν) :=
    (((Lp.memLp u).smul_measure (ENNReal.natCast_ne_top N)).mono_measure h).comp_of_map
      hp.aemeasurable |>.integrable (by norm_num)
  let a := fun (u : Lp ℂ 2 ρ) x => ∫ y, f u (x,y) ∂ν
  let D := fun (u : Lp ℂ 2 ρ) => (hi u).integral_prod_left.toL1 (a u)
  have hd (u : Lp ℂ 2 ρ) : ⇑(D u) =ᵐ[μ] a u := (hi u).integral_prod_left.coeFn_toL1
  let L : Lp ℂ 2 ρ →ₗ[ℂ] Lp ℂ 1 μ := {
    toFun := D
    map_add' := by
      intro u v
      apply Lp.ext
      refine (hd _).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
      have he : f (u+v) =ᵐ[μ.prod ν] f u + f v := hq.ae_eq_comp (Lp.coeFn_add u v)
      filter_upwards [hd u,hd v,Measure.ae_ae_of_ae_prod he,(hi u).prod_right_ae,
        (hi v).prod_right_ae] with x hu hv hx hu' hv'
      rw [Pi.add_apply,hu,hv]
      exact (integral_congr_ae hx).trans (integral_add hu' hv')
    map_smul' := by
      intro c u
      apply Lp.ext
      refine (hd _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul c (D u)).symm)
      have he : f (c • u) =ᵐ[μ.prod ν] c • f u := hq.ae_eq_comp (Lp.coeFn_smul c u)
      filter_upwards [hd u,Measure.ae_ae_of_ae_prod he] with x hu hx
      rw [Pi.smul_apply,hu]
      exact (integral_congr_ae hx).trans (integral_const_mul c _) }
  let C := (N:ℝ≥0∞) ^ (1/(2:ℝ≥0∞)).toReal
  let B := τ Set.univ ^ (1/(1:ℝ≥0∞).toReal - 1/(2:ℝ≥0∞).toReal)
  have hc : C ≠ ∞ := by unfold C; exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp)
  have hb : B ≠ ∞ := by
    unfold B τ
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  suffices hL : ∀ u, ‖L u‖ ≤ (C.toReal * B.toReal) * ‖u‖ from
    ⟨L.mkContinuous _ hL,hd⟩
  intro u
  have hm : eLpNorm (f u) 2 τ ≤ C * eLpNorm (⇑u) 2 ρ := by
    unfold f
    rw [← eLpNorm_map_measure (Lp.stronglyMeasurable u).aestronglyMeasurable hp.aemeasurable]
    refine (eLpNorm_mono_measure _ h).trans_eq ?_
    rw [eLpNorm_smul_measure_of_ne_top (by norm_num : (2:ℝ≥0∞) ≠ ∞)]
    rfl
  have ht : eLpNorm (f u) 1 τ ≤ C * eLpNorm (⇑u) 2 ρ * B :=
    (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1:ℝ≥0∞) ≤ 2)
      (hi u).aestronglyMeasurable).trans (mul_le_mul_of_nonneg_right hm (zero_le _))
  change ‖(hi u).integral_prod_left.toL1 (a u)‖ ≤ _
  rw [L1.norm_of_fun_eq_integral_norm]
  refine (integral_mono (hi u).integral_prod_left.norm (hi u).integral_norm_prod_left
    (fun x => norm_integral_le_integral_norm _)).trans ?_
  rw [← integral_prod _ (hi u).norm,integral_norm_eq_lintegral_enorm (hi u).aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_enorm]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top hc (Lp.eLpNorm_ne_top u)) hb) ht).trans_eq ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,Lp.norm_def]
  ring

section Arithmetic
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens trace_product_haar localMeas localBorel localProper hHaar
  adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "G" => TraceGroup F
local notation "q" => leftProjection (MonoidHom.range (diagonalPGL F))
variable (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    {S : Set (AdeleRing (𝓞 F) F)} (hs : IsAddFundamentalDomain F S ξ)
    (vol : (ξ.restrict S).real Set.univ = 1)
    (μ : Measure (FinitePGL F)) [μ.IsHaarMeasure]
    (η : InfinitePlace F → Measure RealPGL) [∀ v, (η v).IsHaarMeasure]
local notation "ν" => μ.prod (Measure.pi η)
local notation "Ω" => traceVolume μ η
local notation "H" => Lp ℂ 2 Ω

def ttUnipotentMap (p : G × A) := q (axisUnipotent p.2 * p.1)

theorem tt_unipotent_meas : Measurable (ttUnipotentMap (F:=F)) := by
  have hu : Continuous (axisUnipotent (F:=F)) := axisFinite_cont.prodMk axisReal_cont
  exact (leftProjection_measurable _).comp ((hu.comp continuous_snd).mul continuous_fst).measurable

include hs vol in
theorem tt_unipotent_domination {K : Set G} (hk : IsCompact K) :
    ∃ N : ℕ, (((ν).restrict K).prod (ξ.restrict S)).map ttUnipotentMap ≤ (N:ℝ≥0∞) • Ω := by
  letI : T2Space A := by
    unfold AdeleRing InfiniteAdeleRing IsDedekindDomain.FiniteAdeleRing
    infer_instance
  letI : IsFiniteMeasure (ξ.restrict S) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,volume_one_iff.mp vol]
    exact ENNReal.one_lt_top⟩
  have he (a : F) (x y : A) : a +ᵥ (x+y) = (a +ᵥ x)+y :=
    (add_assoc (algebraMap F A a) x y).symm
  obtain ⟨J,hJ,hcover⟩ := periodic_cover hs vol he
  have hu : Continuous (axisUnipotent (F:=F)) := axisFinite_cont.prodMk axisReal_cont
  let D := (axisUnipotent '' J) * K
  obtain ⟨N,hN⟩ := tt_left_compact_bound (diagonalPGL F).range ν ((hJ.image hu).mul hk)
  refine ⟨N,Measure.le_iff.mpr fun B hb => ?_⟩
  rw [Measure.map_apply tt_unipotent_meas hb, Measure.prod_apply_symm (tt_unipotent_meas hb),
    Measure.smul_apply,smul_eq_mul]
  have hi : (∫⁻ _ : A, (N:ℝ≥0∞) * Ω B ∂ξ.restrict S) = (N:ℝ≥0∞) * Ω B := by
    rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,
      volume_one_iff.mp vol,mul_one]
  refine le_trans ?_ hi.le
  apply lintegral_mono
  intro x
  dsimp only
  obtain ⟨a,ha⟩ := hcover x
  let z := axisUnipotent (a +ᵥ x)
  refine le_trans ?_ (hN B hb)
  rw [← measure_preimage_mul ν z (q ⁻¹' B ∩ D),Measure.restrict_apply' hk.measurableSet]
  apply measure_mono
  intro g hg
  refine ⟨?_,z,⟨_,ha,rfl⟩,g,hg.2,rfl⟩
  change q (axisUnipotent (algebraMap F A a+x)*g) ∈ B
  rw [tt_fourier_period]
  exact hg.1

include hs vol in
theorem tt_cusp_closed_ae (u : H) (hu : u ∈ harmonicCuspSpace μ η ξ S) :
    ∀ᵐ g ∂ν, ttConstantTerm ξ (⇑u) S g = 0 := by
  letI : IsFiniteMeasure (ξ.restrict S) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,volume_one_iff.mp vol]
    exact ENNReal.one_lt_top⟩
  suffices h : ∀ K : Set G, IsCompact K → ∀ᵐ g ∂(ν).restrict K, ttConstantTerm ξ (⇑u) S g = 0 by
    have he := (ae_restrict_iUnion_iff (μ:=ν) (compactCovering G)
      (fun g => ttConstantTerm ξ (⇑u) S g = 0)).mpr
        (fun i => h _ (isCompact_compactCovering G i))
    rwa [iUnion_compactCovering,Measure.restrict_univ] at he
  intro K hk
  letI : IsFiniteMeasure ((ν).restrict K) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]; exact hk.measure_lt_top⟩
  obtain ⟨N,hN⟩ := tt_unipotent_domination ξ hs vol μ η hk
  obtain ⟨L,hL⟩ := tt_average_operator ((ν).restrict K) (ξ.restrict S) Ω ttUnipotentMap
    tt_unipotent_meas hN
  have hker : harmonicCuspSpace μ η ξ S ≤ LinearMap.ker L.toLinearMap := by
    have hw : IsClosed (LinearMap.ker L.toLinearMap : Set H) :=
      isClosed_eq L.continuous (continuous_const (y:=(0 : Lp ℂ 1 ((ν).restrict K))))
    apply Submodule.topologicalClosure_minimal _ _ hw
    apply Submodule.span_le.mpr
    rintro v ⟨φ,hφ,rep,cusp⟩
    change L v = 0
    apply Lp.ext
    refine (hL v).trans (EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 1 _).symm)
    have he := tt_constant_ae ξ φ hφ μ η v rep S
    filter_upwards [ae_restrict_of_ae he] with g hg
    exact hg.trans (cusp g)
  have he : L u = 0 := hker hu
  have hv := hL u
  rw [he] at hv
  exact hv.symm.trans (Lp.coeFn_zero ℂ 1 _)

include hs vol in
theorem tt_cusp_closed_pointwise (u : H) (hu : u ∈ harmonicCuspSpace μ η ξ S)
    (φ : TraceQuotient F → ℂ) (hφ : Continuous φ) (rep : ⇑u =ᵐ[Ω] φ)
    {T : Set A} (ht : IsAddFundamentalDomain F T ξ) (g : G) :
    (∫ x in T, φ (q (axisUnipotent x * g)) ∂ξ) = 0 := by
  have h := (tt_constant_zero_iff ξ hs vol φ hφ μ η u rep hs).mp
    (tt_cusp_closed_ae ξ hs vol μ η u hu) g
  refine Eq.trans (ht.setIntegral_eq hs ?_) h
  exact fun a x => congrArg φ (tt_fourier_period g a x)

include hs vol in
theorem tt_cusp_closed_axes (u : H) (hu : u ∈ harmonicCuspSpace μ η ξ S)
    (φ : TraceQuotient F → ℂ) (hφ : Continuous φ) (rep : ⇑u =ᵐ[Ω] φ) :
    ∀ (j : Bool) (y : Aˣ),
      (∫ x in S, φ (q (axisUnipotent x * ttAxisTranslate j y)) ∂ξ) = 0 :=
  tt_cusp_axes ξ hs vol φ hφ μ η u rep hs (tt_cusp_closed_ae ξ hs vol μ η u hu)

end Arithmetic
end QuadraticTwists.Hilbert.Hecke
