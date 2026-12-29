import HilbertHarmonicArchRealization
import HilbertHarmonicLatticePacking

/-! §24, v1 lines 5416–5421. The quadratic multiplicity estimate
for a dilated window gives linear growth by the scaled quadratic
inequality for the two factors of the compact convolution. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Set
open scoped Classical Topology Pointwise ENNReal
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable
  traceQuotientHausdorff traceQuotientOpens trace_product_haar trace_product_right
  traceVolume_finite traceVolume_openPos
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
    (ν : InfinitePlace F → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
    (n : InfinitePlace F → ℕ)
local notation "Ω" => traceVolume (finitePGLHaar F) ν
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)
local notation "R" => traceRight (finitePGLHaar F) ν
local notation "m" => finitePGLHaar F
local notation "Λ" => MonoidHom.range (diagonalPGL F)
local notation "Q" => TraceQuotient F
local notation "G" => TraceGroup F
local notation "dg" => Measure.prod (finitePGLHaar F) (Measure.pi ν)
local notation "q" => leftProjection (MonoidHom.range (diagonalPGL F))

theorem harmonic_dilation_convolution (f : G → ℂ) (hf : Continuous f)
    (hs : HasCompactSupport f) (z : H) (j : InfinitePlace F) {K : Set G} (hk : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 1 ≤ u → ∀ k ∈ K,
      ‖∫ g, f g * z (quotientRight Λ g (q (k * harmonicDilation j u))) ∂dg‖ ≤ C*u := by
  let a := fun g => ‖f g‖^2
  let b := fun y => ‖z y‖^2
  have ha : Integrable a (dg) := (hf.norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (show IsCompact (tsupport f) from hs)
      (fun g h => subset_tsupport _ (fun e => h (by simp [e]))))
  have hb : Integrable b (Ω) :=
    (memLp_two_iff_integrable_sq_norm (Lp.stronglyMeasurable z).aestronglyMeasurable).mp
      (Lp.memLp z)
  obtain ⟨A,hA,Hd⟩ := harmonic_dilation_bound ν j hk (show IsCompact (tsupport f) from hs)
  have pa : 0 ≤ ∫ g, a g ∂dg := integral_nonneg fun _ => sq_nonneg _
  have pb : 0 ≤ ∫ y, b y ∂Ω := integral_nonneg fun _ => sq_nonneg _
  refine ⟨(∫ g, a g ∂dg) + A * (∫ y, b y ∂Ω),by positivity,?_⟩
  intro u hu k hK
  let S := K * {harmonicDilation j u} * tsupport f
  let x := k * harmonicDilation j u
  have hS : IsCompact S := (hk.mul isCompact_singleton).mul hs
  have hsm := hb.smul_measure (ENNReal.ofReal_ne_top (r:=A*u^2))
  have hmap := hsm.mono_measure (Hd u hu)
  have hq := leftProjection_measurable (Λ)
  have hi : Integrable (S.indicator (fun t => b (q t))) (dg) :=
    (integrable_indicator_iff hS.measurableSet).mpr (hmap.comp_measurable hq)
  have he : (∫ t, S.indicator (fun t => b (q t)) t ∂dg) ≤
      A*u^2 * ∫ y, b y ∂Ω := by
    rw [integral_indicator hS.measurableSet,← integral_map hq.aemeasurable hmap.1]
    have hle := integral_mono_measure (Hd u hu)
      (Eventually.of_forall (fun y => show 0 ≤ b y from sq_nonneg _)) hsm
    rwa [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul] at hle
  have hu' : 0 < u := by linarith
  let B := fun t : G => f (x⁻¹*t) * z (q t)
  have eq : (∫ g, f g * z (quotientRight Λ g (q x)) ∂dg) = ∫ t, B t ∂dg := by
    rw [← integral_mul_left_eq_self (μ:=dg) B x]
    simp only [B,inv_mul_cancel_left,quotientRight_project]
  rw [eq]
  have hx : Integrable (fun t => a (x⁻¹*t)) (dg) :=
    ((measurePreserving_mul_left (dg) x⁻¹).integrable_comp ha.aestronglyMeasurable).mpr ha
  refine (norm_integral_le_of_norm_le
    ((hx.const_mul u).add'' (hi.const_mul u⁻¹)) ?_).trans ?_
  · refine Eventually.of_forall fun t => ?_
    simp only [B,norm_mul]
    by_cases ht : t ∈ S
    · rw [indicator_of_mem ht]
      apply le_of_mul_le_mul_left _ hu'
      rw [mul_add, mul_inv_cancel_left₀ hu'.ne']
      unfold a b
      nlinarith [sq_nonneg (u * ‖f (x⁻¹*t)‖ - ‖z (q t)‖),
        mul_nonneg (mul_nonneg hu'.le (norm_nonneg (f (x⁻¹*t)))) (norm_nonneg (z (q t)))]
    have hz : f (x⁻¹*t) = 0 := by
      by_contra h
      exact ht ⟨x,mul_mem_mul hK (mem_singleton _),_,subset_tsupport f h,mul_inv_cancel_left x t⟩
    simp [indicator_of_not_mem ht,a,hz]
  rw [integral_add (hx.const_mul u) (hi.const_mul u⁻¹),integral_const_mul,integral_const_mul,
    integral_mul_left_eq_self]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ u⁻¹))).trans ?_
  exact le_of_eq (by field_simp; ring)


/-- A single compact set and place are fixed through the algebraic span. -/
def harmonicLinearGrowth (j : InfinitePlace F) (K : Set G) : Submodule ℂ H where
  carrier := {z | ∃ φ : Q → ℂ, Continuous φ ∧ ⇑z =ᵐ[Ω] φ ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 1 ≤ u → ∀ k ∈ K, ‖φ (q (k * harmonicDilation j u))‖ ≤ C*u}
  zero_mem' := ⟨0,continuous_const,Lp.coeFn_zero ℂ 2 (Ω),0,le_rfl,by simp⟩
  add_mem' := by
    rintro u v ⟨f,hf,hu,C,hC,b⟩ ⟨g,hg,hv,D,hD,d⟩
    refine ⟨f+g,hf.add hg,(Lp.coeFn_add u v).trans (hu.add hv),C+D,add_nonneg hC hD,?_⟩
    intro t ht k hk
    rw [Pi.add_apply,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (b t ht k hk) (d t ht k hk))
  smul_mem' := by
    rintro c u ⟨f,hf,hu,C,hC,b⟩
    refine ⟨c • f,(continuous_const (y:=c)).smul hf,
      (Lp.coeFn_smul c u).trans (hu.const_smul c),‖c‖*C,by positivity,?_⟩
    intro t ht k hk
    rw [Pi.smul_apply,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (b t ht k hk) (norm_nonneg _)

/-- Retain the explicit integral representative in WW-F626, so that
the bound applies pointwise even on the exceptional null set. -/
theorem harmonic_compact_growth (f : G → ℂ) (hf : Continuous f) (hs : HasCompactSupport f)
    (z : H) (j : InfinitePlace F) {K : Set G} (hk : IsCompact K) :
    (∫ g, f g • R g z ∂dg) ∈ harmonicLinearGrowth ν j K := by
  let Γ := MonoidHom.range (diagonalPGL F)
  let μ := (dg)
  letI := leftProjection_borel Γ
  letI := leftVolume_finite Γ μ
  let k := fun g y => f g * z (quotientRight Γ g y)
  have hi := hf.integrable_of_hasCompactSupport (μ:=μ) hs
  refine ⟨_,harmonic_compact_lift Γ μ f hf hs z,?_,harmonic_dilation_convolution ν f hf hs z j hk⟩
  change ⇑(isometricIntegral (rightRegular Γ μ) (rightRegular_continuous Γ μ) hf hi z)
    =ᵐ[leftVolume Γ μ] (fun y => ∫ g, k g y ∂μ)
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun t _ ht => integrableOn_Lp_of_measure_ne_top _ (by norm_num) ht.ne)
    (fun t _ ht => (harmonic_compact_joint Γ μ f hf hs z ht.ne).integral_prod_right) ?_
  intro t ht hνt
  rw [← L2.inner_indicatorConstLp_one ht hνt.ne]
  erw [isometricIntegral_pair]
  rw [
    ← integral_integral_swap (f:=k) (harmonic_compact_joint Γ μ f hf hs z hνt.ne)]
  apply integral_congr_ae
  refine Eventually.of_forall fun g => ?_
  dsimp only
  rw [L2.inner_indicatorConstLp_one,← integral_const_mul]
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [rightRegular_ae Γ μ g z] with y hy
  exact congrArg (f g * ·) hy

theorem harmonic_finite_growth (f : FinitePGL F → ℂ) (hf : Continuous f)
    (hs : HasCompactSupport f) (z : H) (hz : z ∈ harmonicArchSmooth ν)
    (j : InfinitePlace F) {K : Set G} (hw : IsCompact K) :
    (∫ g, f g • R (g,1) z ∂m) ∈ harmonicLinearGrowth ν j K := by
  let T := isometricIntegral (μ:=m) (fun g => R (g,1))
    (fun x => (traceRight_continuous m ν x).comp (continuous_id.prodMk continuous_const))
    hf (hf.integrable_of_hasCompactSupport hs)
  suffices h : harmonicArchSmooth ν ≤ (harmonicLinearGrowth ν j K).comap T from h hz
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
  change T (∫ a, B a ∂Measure.pi ν) ∈ harmonicLinearGrowth ν j K
  rw [he]
  exact harmonic_compact_growth ν k hc ht w j hw


theorem harmonic_realization_growth (z : harmonicFiniteSmooth ν n)
    (j : InfinitePlace F) {K : Set G} (hw : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 1 ≤ u → ∀ k ∈ K,
      ‖harmonicRealization ν n z (q (k * harmonicDilation j u))‖ ≤ C*u := by
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp z.property.2
  obtain ⟨h,h1,h0,hk,hb⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x:=(1:FinitePGL F))) ho.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr (singleton_subset_iff.mpr hu))
  let f := fun g => (h g : ℂ)
  have hf : Continuous f := Complex.continuous_ofReal.comp h.continuous
  have hs : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact hk
    intro g hg
    exact subset_tsupport h (fun he => hg (by simp [f,he]))
  have ha := harmonic_finite_growth ν f hf hs z.val (harmonic_arch_factorization ν n z.property.1) j hw
  have eq (g : FinitePGL F) : f g • R (g,1) z.val = f g • z.val := by
    by_cases hg : g ∈ U
    · exact congrArg (fun x : H => f g • x) (hU hg)
    simp [f,h0 (show g ∈ Uᶜ from hg)]
  have hi := h.continuous.integrable_of_hasCompactSupport (μ:=m) hk
  have hp := integral_pos_of_integrable_nonneg_nonzero (x:=1) h.continuous hi
    (fun g => (hb g).1) (by rw [h1 (mem_singleton _)]; exact one_ne_zero)
  simp_rw [eq] at ha
  rw [integral_smul_const] at ha
  have hn : (∫ g, f g ∂m) ≠ 0 := by
    unfold f
    rw [integral_complex_ofReal]
    exact Complex.ofReal_ne_zero.mpr hp.ne'
  have he := (harmonicLinearGrowth ν j K).smul_mem (∫ g, f g ∂m)⁻¹ ha
  rw [inv_smul_smul₀ hn] at he

  obtain ⟨φ,hφ,ae,bound⟩ := he
  have eq := Measure.eq_of_ae_eq ((harmonic_realization_ae ν n z).symm.trans ae)
    (harmonicRealization ν n z).continuous hφ
  rw [eq]
  exact bound

end QuadraticTwists.Hilbert.Hecke
