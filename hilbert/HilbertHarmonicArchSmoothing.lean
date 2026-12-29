import HilbertHarmonicArchEvaluation
import HilbertTTCuspClosure

/-! §24, v1 lines 5512–5519. Continuous representatives from
compactly supported convolution. The input vector may be any
quotient L² class. Local integrability of its lift follows from
the finite chart bound, without finite volume of the quotient. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Set
open scoped Classical Pointwise ENNReal InnerProductSpace Topology
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G)
    [DiscreteTopology Γ] [Countable Γ]
    (μ : Measure G) [μ.IsHaarMeasure]
local notation "Ω" => leftVolume Γ μ
local notation "q" => leftProjection Γ
variable (f : G → ℂ) (hf : Continuous f) (hs : HasCompactSupport f) (z : Lp ℂ 2 (leftVolume Γ μ))

omit [T2Space G] [LocallyCompactSpace G] in
theorem harmonic_lift_integrable {K : Set G} (hk : IsCompact K) :
    IntegrableOn (fun x => z (q x)) K μ := by
  obtain ⟨N,hN⟩ := tt_left_compact_bound Γ μ hk
  have h : (μ.restrict K).map q ≤ (N:ℝ≥0∞) • Ω := by
    refine Measure.le_iff.mpr fun B hb => ?_
    rw [Measure.map_apply (leftProjection_measurable Γ) hb,
      Measure.restrict_apply (leftProjection_measurable Γ hb),Measure.smul_apply,smul_eq_mul]
    exact hN B hb
  letI : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hk.measure_lt_top (μ:=μ)⟩
  exact ((((Lp.memLp z).smul_measure (ENNReal.natCast_ne_top N)).mono_measure h).comp_of_map
    (leftProjection_measurable Γ).aemeasurable).integrable (by norm_num)

include hf hs in
theorem harmonic_compact_lift :
    Continuous (fun y => ∫ g, f g * z (quotientRight Γ g y) ∂μ) := by
  apply ((leftProjection_open Γ).isQuotientMap (leftProjection_cont Γ)
    (leftProjection_surj Γ)).continuous_iff.mpr
  let B := fun x t : G => f (x⁻¹*t) * z (q t)
  have eq (x : G) : (∫ g, f g * z (quotientRight Γ g (q x)) ∂μ) = ∫ t, B x t ∂μ := by
    rw [← integral_mul_left_eq_self (μ:=μ) (B x) x]
    simp only [B,inv_mul_cancel_left,quotientRight_project]
  simp only [Function.comp_def,eq]
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨C,hC,hx⟩ := exists_compact_mem_nhds x
  let K := C * tsupport f
  have hk : IsCompact K := hC.mul hs
  obtain ⟨M,hM⟩ := (show IsCompact (tsupport f) from hs).exists_bound_of_continuousOn
    hf.continuousOn
  have hi := (harmonic_lift_integrable Γ μ z hk).norm.const_mul |M|
  refine continuousAt_of_dominated (μ:=μ) (x₀:=x) (F:=B)
    (bound:=K.indicator (fun t => |M| * ‖z (q t)‖)) ?_ ?_
    ((integrable_indicator_iff hk.measurableSet).mpr hi) ?_
  · exact Eventually.of_forall fun y =>
      (((hf.comp (continuous_const.mul continuous_id)).measurable).mul
        ((Lp.stronglyMeasurable z).measurable.comp (leftProjection_measurable Γ))).aestronglyMeasurable
  · filter_upwards [hx] with y hy
    refine Eventually.of_forall fun t => ?_
    by_cases ht : f (y⁻¹*t) = 0
    · rw [show B y t = 0 from by simp [B,ht],norm_zero]
      exact indicator_nonneg (fun _ _ => by positivity) _
    have hu := subset_tsupport f ht
    have htK : t ∈ K := ⟨y,hy,y⁻¹*t,hu,mul_inv_cancel_left y t⟩
    rw [indicator_of_mem htK]
    unfold B
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hM _ hu).trans (le_abs_self _)) (norm_nonneg _)
  exact Eventually.of_forall fun t =>
    ((hf.comp (continuous_inv.mul continuous_const)).mul continuous_const).continuousAt

variable [μ.IsMulRightInvariant]
include hf hs in
theorem harmonic_compact_joint {t : Set (G ⧸ Γ)} (ht : Ω t ≠ ∞) :
    Integrable (fun p : G × (G ⧸ Γ) => f p.1 * z (quotientRight Γ p.1 p.2))
      (μ.prod ((Ω).restrict t)) := by
  let K := tsupport f
  have hk : IsCompact K := hs
  let π := fun p : G × (G ⧸ Γ) => quotientRight Γ p.1 p.2
  have hp : Measurable π := quotientRight_joint_measurable Γ
  let τ := (μ.restrict K).prod ((Ω).restrict t)
  letI : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hk.measure_lt_top (μ:=μ)⟩
  letI : IsFiniteMeasure ((Ω).restrict t) := ⟨by simpa using ht.lt_top⟩
  have h : τ.map π ≤ (μ K) • Ω := by
    refine Measure.le_iff.mpr fun A ha => ?_
    unfold τ
    rw [Measure.map_apply hp ha,Measure.prod_apply (hp ha),Measure.smul_apply,smul_eq_mul]
    have eq : (∫⁻ _ : G, Ω A ∂μ.restrict K) = μ K * Ω A := by
      rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,mul_comm]
    refine le_trans ?_ eq.le
    apply lintegral_mono
    intro g
    exact (Measure.restrict_le_self _).trans
      (quotientRight_preserving Γ μ g |>.measure_preimage ha.nullMeasurableSet).le
  have hi : Integrable (fun p => z (π p)) τ :=
    ((((Lp.memLp z).smul_measure hk.measure_lt_top.ne).mono_measure h).comp_of_map
      hp.aemeasurable).integrable (by norm_num)
  let k := fun p : G × (G ⧸ Γ) => f p.1 * z (π p)
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hf.continuousOn
  have hB (g : G) : ‖f g‖ ≤ |M| := by
    by_cases hg : f g = 0
    · simp [hg]
    exact (hM g (subset_tsupport f hg)).trans (le_abs_self _)
  have hi' : Integrable k τ := hi.bdd_mul (hf.measurable.comp measurable_fst).aestronglyMeasurable
    ⟨|M|,fun p => hB p.1⟩
  unfold τ at hi'
  rw [Measure.restrict_prod_eq_prod_univ] at hi'
  have he : (K ×ˢ (univ : Set (G ⧸ Γ))).indicator k = k := by
    apply Set.indicator_eq_self.mpr
    intro p hp
    exact ⟨subset_tsupport f (left_ne_zero_of_mul hp),mem_univ _⟩
  change Integrable k _
  rw [← he]
  exact (integrable_indicator_iff (hk.measurableSet.prod MeasurableSet.univ)).mpr hi'

include hf hs in
theorem harmonic_compact_rep :
    (∫ g, f g • rightRegular Γ μ g z ∂μ) ∈ continuousClasses Ω := by
  letI := leftProjection_borel Γ
  letI := leftVolume_finite Γ μ
  let k := fun g y => f g * z (quotientRight Γ g y)
  have hi := hf.integrable_of_hasCompactSupport (μ:=μ) hs
  refine ⟨_,harmonic_compact_lift Γ μ f hf hs z,?_⟩
  change ⇑(isometricIntegral (rightRegular Γ μ) (rightRegular_continuous Γ μ) hf hi z)
    =ᵐ[Ω] (fun y => ∫ g, k g y ∂μ)
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun t _ ht => integrableOn_Lp_of_measure_ne_top _ (by norm_num) ht.ne)
    (fun t _ ht => (harmonic_compact_joint Γ μ f hf hs z ht.ne).integral_prod_right) ?_
  intro t ht hνt
  rw [← L2.inner_indicatorConstLp_one ht hνt.ne,isometricIntegral_pair,
    ← integral_integral_swap (f:=k) (harmonic_compact_joint Γ μ f hf hs z hνt.ne)]
  apply integral_congr_ae
  refine Eventually.of_forall fun g => ?_
  dsimp only
  rw [L2.inner_indicatorConstLp_one,← integral_const_mul]
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [rightRegular_ae Γ μ g z] with y hy
  exact congrArg (f g * ·) hy
end


attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable
  traceQuotientHausdorff traceQuotientOpens trace_product_haar trace_product_right
  traceVolume_finite traceVolume_openPos

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
    (ν : InfinitePlace F → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "A" => (InfinitePlace F → RealPGL)
local notation "Ω" => traceVolume (finitePGLHaar F) ν
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)
local notation "R" => traceRight (finitePGLHaar F) ν
local notation "m" => finitePGLHaar F
local notation "dg" => Measure.prod (finitePGLHaar F) (Measure.pi ν)

/- Algebraic span, without closure. Smoothing at infinity only.
The input vectors need neither regularity nor level invariance. -/
def harmonicArchSmooth : Submodule ℂ H :=
  Submodule.span ℂ {z | ∃ (b : A → ℂ), Continuous b ∧ HasCompactSupport b ∧
    ∃ w : H, (∫ a, b a • R (1,a) w ∂Measure.pi ν) = z}

theorem harmonic_finite_smooth (f : FinitePGL F → ℂ) (hf : Continuous f)
    (hs : HasCompactSupport f) (z : H) (hz : z ∈ harmonicArchSmooth ν) :
    (∫ g, f g • R (g,1) z ∂m) ∈ continuousClasses Ω := by
  let T := isometricIntegral (μ:=m) (fun g => R (g,1))
    (fun x => (traceRight_continuous m ν x).comp (continuous_id.prodMk continuous_const))
    hf (hf.integrable_of_hasCompactSupport hs)
  suffices h : harmonicArchSmooth ν ≤ (continuousClasses Ω).comap T from h hz
  apply Submodule.span_le.mpr
  rintro _ ⟨b,hb,hk,w,rfl⟩
  let B := fun a => b a • R (1,a) w
  let k := fun g : TraceGroup F => f g.1 * b g.2
  have hc : Continuous k := (hf.comp continuous_fst).mul (hb.comp continuous_snd)
  have ht : HasCompactSupport k := by
    refine HasCompactSupport.intro ((show IsCompact (tsupport f) from hs).prod hk) ?_
    intro x hx
    exact Classical.byContradiction fun h => hx ⟨subset_tsupport f (left_ne_zero_of_mul h),
      subset_tsupport b (right_ne_zero_of_mul h)⟩
  have hi := orbit_smul_integrable (R) (traceRight_continuous m ν) hc
    (hc.integrable_of_hasCompactSupport (μ:=dg) ht) w
  have he : T (∫ a, B a ∂Measure.pi ν) = ∫ g, k g • R g w ∂dg := by
    change (∫ g, f g • R (g,1) (∫ a, B a ∂Measure.pi ν) ∂m) = _
    rw [integral_prod _ hi]
    apply integral_congr_ae
    filter_upwards with g
    have eq : R (g,1) (∫ a, B a ∂Measure.pi ν) =
        ∫ a, R (g,1) (B a) ∂Measure.pi ν :=
      ((R (g,1)).toLinearIsometry.integral_comp_comm (μ:=Measure.pi ν) B).symm
    rw [eq,← integral_smul]
    apply integral_congr_ae
    filter_upwards with a
    unfold B k
    rw [map_smul,← traceRight_mul,Prod.mk_mul_mk,one_mul,mul_one,mul_smul]
  change T (∫ a, B a ∂Measure.pi ν) ∈ continuousClasses Ω
  rw [he]
  exact harmonic_compact_rep (diagonalPGL F).range dg k hc ht w

theorem harmonic_smooth_level (n : InfinitePlace F → ℕ) (N : Ideal (𝓞 F))
    (K : Set (FinitePGL F)) (ho : IsOpen K) (hk : IsCompact K)
    (hn : K.Nonempty) (hl : K ⊆ KLLevelSet N)
    (smooth : KLFixed ν (harmonicArchSpace ν n) N ≤ harmonicArchSmooth ν) :
    ContinuousReps (KLFixed ν (harmonicArchSpace ν n) N) := by
  intro z
  let f := K.indicator (fun _ => (1:ℂ))
  have hf : Continuous f := (show IsClopen K from ⟨hk.isClosed,ho⟩).continuous_indicator
    continuous_const
  have hs : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact hk
    Set.support_indicator_subset
  have hm := harmonic_finite_smooth ν f hf hs z.val (smooth z.property)
  have hp : 0 < (m).real K := ENNReal.toReal_pos (ho.measure_pos m hn).ne' hk.measure_lt_top.ne
  have he : (∫ g, f g • R (g,1) z.val ∂m) = ((m).real K:ℂ) • z.val := by
    have eq (g : FinitePGL F) : f g • R (g,1) z.val = K.indicator (fun _ => z.val) g := by
      by_cases h : g ∈ K
      · simp [f,h,z.property.2 g (hl h)]
      simp [f,h]
    simp_rw [eq]
    rw [integral_indicator ho.measurableSet,setIntegral_const,Complex.coe_smul]
  rw [he] at hm
  have hv := (continuousClasses Ω).smul_mem (((m).real K:ℂ)⁻¹) hm
  rw [inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hp.ne')] at hv
  exact hv

omit [Countable F] [IsTotallyReal F] in
theorem harmonic_local_level (w : FinitePlace F) (r : ℕ) :
    IsOpen (kOneImage w r) ∧ IsCompact (kOneImage w r) := by
  let K := fieldAt w
  let q := (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
  have hq : 1 < q := by
    unfold q
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  let a := (q^r)⁻¹
  have ha : 0 < a := inv_pos.mpr (pow_pos (zero_lt_one.trans hq) _)
  have ha' : a ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hq.le)
  let C := sphericalWindow w 0 ∩
    (fun x : Matrix (Fin 2) (Fin 2) K => x 1 0) ⁻¹' Metric.closedBall 0 a
  have entry (i j : Fin 2) : Continuous (fun x : Matrix (Fin 2) (Fin 2) K => x i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have hc : IsCompact C := (spherical_window_compact w 0).inter_right
    (Metric.isClosed_closedBall.preimage (entry 1 0))
  have ho : IsOpen (sphericalWindow w 0) := by
    have ball : IsOpen {x : K | ‖x‖ ≤ 1} := by
      simpa [Metric.closedBall,dist_zero_right] using
        (IsUltrametricDist.isOpen_closedBall (0:K) (one_ne_zero : (1:ℝ) ≠ 0))
    have e : IsOpen {x : K | ‖x‖ = 1} := by
      simpa [Metric.sphere,dist_zero_right] using
        (IsUltrametricDist.isOpen_sphere (0:K) (one_ne_zero : (1:ℝ) ≠ 0))
    have h : IsOpen {x : Matrix (Fin 2) (Fin 2) K | ∀ i j, ‖x i j‖ ≤ 1} := by
      simp only [setOf_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        ball.preimage (entry i j)
    simp only [sphericalWindow,Nat.cast_zero,neg_zero,Real.rpow_zero,setOf_and]
    exact h.inter (e.preimage (continuous_id' (X:=Matrix (Fin 2) (Fin 2) K)).matrix_det)
  have hop : IsOpen C :=
    ho.inter ((IsUltrametricDist.isOpen_closedBall _ ha.ne').preimage (entry 1 0))
  have he : {x : InvertibleAt w | levelRep w r x} = Subtype.val ⁻¹' C := by
    ext x
    simp only [C,mem_preimage,mem_inter_iff,sphericalWindow,mem_setOf_eq,levelRep,
      Nat.cast_zero,neg_zero,Real.rpow_zero,Fin.forall_fin_two,Metric.mem_closedBall,dist_zero_right]
    change _ ∧ _ ∧ _ ∧ ‖x.val 1 0‖ ≤ a ∧ _ ↔ _
    exact ⟨fun h => ⟨⟨⟨⟨h.2.1,h.2.2.1⟩,h.2.2.2.1.trans ha',h.2.2.2.2⟩,h.1⟩,h.2.2.2.1⟩,
      fun h => ⟨h.1.2,h.1.1.1.1,h.1.1.1.2,h.2,h.1.1.2.2⟩⟩
  rw [kOneImage_eq,he]
  let T := pglAtHomeo w '' (projAt w '' (Subtype.val ⁻¹' C))
  suffices h : IsOpen T ∧ IsCompact T by
    simpa only [T,Set.image_image,Function.comp_def] using h
  unfold T
  refine ⟨(pglAtHomeo w).isOpenMap _ (projective_open w _ (hop.preimage continuous_subtype_val)),
    IsCompact.image (IsCompact.image ?_ (show Continuous (projAt w) from continuous_coinduced_rng))
      (pglAtHomeo w).continuous⟩
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,Set.image_preimage_eq_of_subset]
  · exact hc
  intro M hM
  have hd : ‖M.det‖ = 1 := by simpa using hM.1.2
  exact ⟨⟨M,norm_ne_zero_iff.mp (hd.trans_ne one_ne_zero)⟩,rfl⟩

omit [Countable F] [IsTotallyReal F] in
theorem harmonic_global_level (N : Ideal (𝓞 F)) (hn : N ≠ 0) :
    IsOpen (KLLevelSet N) ∧ IsCompact (KLLevelSet N) := by
  obtain ⟨E,hE,_⟩ := ideal_places hn
  let B := fun w => kOneImage w (localExponent N w)
  have out (w) (hw : w ∉ E) : B w = unitAt w := by
    unfold B
    rw [hE w hw,kOneImage_zero]
  letI : ∀ w : FinitePlace F, T2Space (LocalPGL (fieldAt w)) := fun _ => localPGLHausdorff
  refine ⟨?_,restricted_box_compact unitAt E B (fun w => (harmonic_local_level w _).2)
    (fun w hw => (out w hw).subset)⟩
  have he : KLLevelSet N = restrictedWindow unitAt E ∩
      ⋂ w ∈ E, (fun g : FinitePGL F => g w) ⁻¹' B w := by
    ext g
    simp only [mem_inter_iff,mem_iInter,mem_preimage]
    constructor
    · intro h
      exact ⟨fun w hw => out w hw ▸ (show g w ∈ B w from h w),fun w _ => h w⟩
    rintro ⟨h,h'⟩ w
    by_cases hw : w ∈ E
    · exact h' w hw
    change g w ∈ B w
    rw [out w hw]
    exact h w hw
  rw [he]
  exact (restricted_window_clopen unitAt E integralPGL_open
    (fun w => (integralPGL_compact w).isClosed)).isOpen.inter
      (isOpen_biInter_finset fun w _ =>
        (harmonic_local_level w _).1.preimage (restricted_eval unitAt w))

theorem harmonic_arch_reps (n : InfinitePlace F → ℕ)
    (smooth : ∀ N : Ideal (𝓞 F), N ≠ 0 →
      KLFixed ν (harmonicArchSpace ν n) N ≤ harmonicArchSmooth ν) :
    ∀ N : Ideal (𝓞 F), N ≠ 0 → ContinuousReps (KLFixed ν (harmonicArchSpace ν n) N) := by
  intro N hn
  obtain ⟨ho,hk⟩ := harmonic_global_level N hn
  exact harmonic_smooth_level ν n N _ ho hk ⟨1,harmonic_kl_one N⟩ Subset.rfl (smooth N hn)

end QuadraticTwists.Hilbert.Hecke
