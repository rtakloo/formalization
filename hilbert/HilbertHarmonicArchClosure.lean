import HilbertHarmonicArchCusp

/-! §24, v1 lines 5514–5515. Cuspidality for Hilbert holomorphic
vectors without any finite smoothness condition. Compact averages
preserve the archimedean equations and approximate the identity. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Set
open scoped Classical InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar adelicMeas adelicBorel fieldMeas addA
  axisAction axisConst axisMeas axisInv finitePGLHaar_isHaar
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
    (ν : InfinitePlace F → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
    (n : InfinitePlace F → ℕ)
local notation "A" => AdeleRing (𝓞 F) F
local notation "G" => TraceGroup F
local notation "m" => finitePGLHaar F
local notation "Ω" => traceVolume (finitePGLHaar F) ν
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)
local notation "R" => traceRight (finitePGLHaar F) ν

theorem harmonic_arch_intertwine (T : H →L[ℂ] H)
    (comm : ∀ a z, R (1,a) (T z) = T (R (1,a) z)) (z : H)
    (hz : z ∈ harmonicArchSpace ν n) :
    T z ∈ harmonicArchSpace ν n := by
  intro j
  constructor
  · intro β
    rw [comm,(hz j).1 β,map_smul]
  let ρ := fun g : RealPGL => R (1,Pi.mulSingle j g)
  have he : harmonicHolOrbit (n j) ρ (T z) = T ∘ harmonicHolOrbit (n j) ρ z := by
    funext s
    simp only [harmonicHolOrbit,Function.comp_apply,ρ,comm,map_smul]
  change DifferentiableOn ℂ (harmonicHolOrbit (n j) ρ (T z)) harmonicUpper
  rw [he]
  exact T.differentiable.comp_differentiableOn (hz j).2

theorem harmonic_arch_convolve (f : FinitePGL F → ℂ) (hf : Continuous f)
    (hi : Integrable f m) (z : H) (hz : z ∈ harmonicArchSpace ν n) :
    (∫ g, f g • R (g,1) z ∂m) ∈ harmonicArchSpace ν n := by
  let L := isometricIntegral (fun g => R (g,1))
    (fun x => (traceRight_continuous m ν x).comp (continuous_id.prodMk continuous_const))
    hf hi
  have hL (x : H) : ‖L x‖ ≤ (∫ g, ‖f g‖ ∂m) * ‖x‖ := by
    change ‖∫ g, f g • R (g,1) x ∂m‖ ≤ _
    apply (norm_integral_le_integral_norm _).trans
    simp only [norm_smul,LinearIsometryEquiv.norm_map,integral_mul_const,le_refl]
  let T := L.mkContinuous _ hL
  refine harmonic_arch_intertwine ν n T ?_ z hz
  intro a x
  change R (1,a) (∫ g, f g • R (g,1) x ∂m) =
    ∫ g, f g • R (g,1) (R (1,a) x) ∂m
  refine Eq.trans ((R (1,a)).toLinearIsometry.integral_comp_comm
    (μ:=m) (fun g => f g • R (g,1) x)).symm ?_
  apply integral_congr_ae
  filter_upwards with g
  change R (1,a) (f g • R (g,1) x) = _
  rw [map_smul,← traceRight_mul,← traceRight_mul,Prod.mk_mul_mk,Prod.mk_mul_mk,
    one_mul,mul_one,mul_one,one_mul]

variable (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    {S : Set (AdeleRing (𝓞 F) F)} (hs : IsAddFundamentalDomain F S ξ)
    (vol : (ξ.restrict S).real Set.univ = 1)
    (j : InfinitePlace F) (hj : 1 < n j+1)
local notation "W" => harmonicCuspSpace (finitePGLHaar F) ν ξ S

include hs vol hj in
theorem harmonic_convolution_cusp (f : FinitePGL F → ℂ) (hf : Continuous f)
    (hk : HasCompactSupport f) (z : H) (hz : z ∈ harmonicArchSpace ν n) :
    (∫ g, f g • R (g,1) z ∂m) ∈ W := by
  let w : H := ∫ g, f g • R (g,1) z ∂m
  have hw : w ∈ harmonicArchSpace ν n :=
    harmonic_arch_convolve ν n f hf (hf.integrable_of_hasCompactSupport hk) z hz
  have hg {K : Set G} (hK : IsCompact K) : w ∈ harmonicLinearGrowth ν j K :=
    harmonic_finite_growth ν f hf hk z (harmonic_arch_factorization ν n hz) j hK
  obtain ⟨φ,hφ,he,_⟩ := hg (K:=∅) isCompact_empty
  have ha : ⇑w =ᵐ[Ω] φ := he
  apply Submodule.le_topologicalClosure
  refine Submodule.subset_span ⟨φ,hφ,ha,harmonic_growth_cusp ξ hs vol n φ hφ
    (harmonic_arch_point ν n w hw φ hφ ha) j hj ?_⟩
  intro K hK
  obtain ⟨ψ,hψ,hp,h⟩ := hg hK
  have eq : φ = ψ := Measure.eq_of_ae_eq (ha.symm.trans hp) hφ hψ
  rw [eq]
  exact h

theorem harmonic_finite_approximate (z : H) {ε : ℝ} (he : 0 < ε) :
    ∃ f : FinitePGL F → ℂ, Continuous f ∧ HasCompactSupport f ∧
      (∫ g, f g ∂m) = 1 ∧ (∫ g, ‖f g‖ ∂m) = 1 ∧
      dist z (∫ g, f g • R (g,1) z ∂m) < ε := by
  have hr (x : H) : Continuous (fun g : FinitePGL F => R (g,1) x) :=
    (traceRight_continuous m ν x).comp (continuous_id.prodMk continuous_const)
  let U := {g : FinitePGL F | ‖z - R (g,1) z‖ < ε/2}
  have ho : IsOpen U := isOpen_lt (continuous_const.sub (hr z)).norm continuous_const
  have hu : (1 : FinitePGL F) ∈ U := by
    change ‖z - R 1 z‖ < ε/2
    rw [traceRight_one,sub_self,norm_zero]
    exact half_pos he
  obtain ⟨h,h1,h0,hk,hb⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x:=(1:FinitePGL F))) ho.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr (singleton_subset_iff.mpr hu))
  let M := ∫ g, h g ∂m
  have hi := h.continuous.integrable_of_hasCompactSupport (μ:=m) hk
  have hp : 0 < M := integral_pos_of_integrable_nonneg_nonzero (x:=1) h.continuous hi
    (fun g => (hb g).1) (by rw [h1 (mem_singleton _)]; exact one_ne_zero)
  let f := fun g => ((h g / M : ℝ):ℂ)
  have hf : Continuous f := Complex.continuous_ofReal.comp (h.continuous.div_const M)
  have hs : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact hk
    intro g hg
    exact subset_tsupport h (fun e => hg (by simp [f,e]))
  have hn (g) : ‖f g‖ = h g / M :=
    (Complex.norm_real _).trans (Real.norm_of_nonneg (div_nonneg (hb g).1 hp.le))
  have hm : (∫ g, h g / M ∂m) = 1 := by rw [integral_div]; exact div_self hp.ne'
  have hμ : (∫ g, f g ∂m) = 1 := by unfold f; rw [integral_complex_ofReal,hm,Complex.ofReal_one]
  have hν : (∫ g, ‖f g‖ ∂m) = 1 := by simp_rw [hn]; exact hm
  refine ⟨f,hf,hs,hμ,hν,?_⟩
  have hfi := hf.integrable_of_hasCompactSupport (μ:=m) hs
  have bound : ‖∫ g, f g • z - f g • R (g,1) z ∂m‖ ≤ ∫ g, ‖f g‖ * (ε/2) ∂m := by
    refine norm_integral_le_of_norm_le (hfi.norm.mul_const _) ?_
    filter_upwards with g
    rw [← smul_sub,norm_smul]
    by_cases hg : g ∈ U
    · exact mul_le_mul_of_nonneg_left (le_of_lt hg) (norm_nonneg _)
    simp [f,h0 (show g ∈ Uᶜ from hg)]
  rw [integral_sub (hfi.smul_const z)
    (orbit_smul_integrable (fun g => R (g,1)) hr hf hfi z),
    integral_smul_const,hμ,one_smul,integral_mul_const,hν,one_mul] at bound
  rw [dist_eq_norm]
  exact bound.trans_lt (half_lt_self he)

include hs vol hj in
theorem harmonic_arch_cusp : harmonicArchSpace ν n ≤ W := by
  intro z hz
  have hclosed : IsClosed (↑(W) : Set H) := Submodule.isClosed_topologicalClosure _
  change z ∈ (↑(W) : Set H)
  rw [← hclosed.closure_eq,Metric.mem_closure_iff]
  intro ε he
  obtain ⟨f,hf,hk,_,_,hd⟩ := harmonic_finite_approximate ν z he
  exact ⟨_,harmonic_convolution_cusp ν n ξ hs vol j hj f hf hk z hz,hd⟩

include hs vol hj in
theorem harmonic_arch_cusp_summand (Q : Submodule ℂ H) (hq : IsClosed (Q : Set H))
    (iq : ∀ x, ∀ z ∈ Q, R x z ∈ Q)
    (irr : ∀ Y : Submodule ℂ H, Y ≤ Q → Y ≠ ⊥ → IsClosed (Y : Set H) →
      (∀ x, ∀ z ∈ Y, R x z ∈ Y) → Y = Q)
    (v : H) (hv : v ∈ Q) (hn : v ≠ 0) (hw : v ∈ harmonicArchSpace ν n) :
    Q ≤ W := by
  have hc := harmonic_arch_cusp ν n ξ hs vol j hj hw
  rw [← harmonic_cyclic m ν Q hq iq irr v hv hn]
  apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  exact tt_cusp_right m ν ξ S g v hc


/- Totality on the full cuspidal spectrum descends to the holomorphic
part. No new completeness or finite-dimensionality premise for the
holomorphic summands is needed. -/
include hs vol hj in
theorem harmonic_arch_total {ι : Type} (Q : ι → Submodule ℂ H)
    (spec : HarmonicSpectrum (R) (W) Q) (z : H) (hz : z ∈ harmonicArchSpace ν n)
    (ho : ∀ i, ∀ y ∈ Q i, y ∈ harmonicArchSpace ν n → ⟪z,y⟫_ℂ = 0) :
    z = 0 := by
  have hm (g : G) (x : H) : R g (R g⁻¹ x) = x := by
    rw [← traceRight_mul,mul_inv_cancel,traceRight_one]
  apply spec.total z (harmonic_arch_cusp ν n ξ hs vol j hj hz)
  intro i y hy
  obtain ⟨p,hp,he,hr⟩ := harmonic_spectral_projection (R) (W) Q hm spec i
  have h := harmonic_arch_intertwine ν n p (fun a x => (hr (1,a) x).symm) z hz
  have hzero : p z = 0 := by
    have h' := he z (p z) (hp z)
    rw [inner_sub_left,ho i _ (hp z) h,zero_sub,neg_eq_zero] at h'
    exact inner_self_eq_zero.mp h'
  simpa only [hzero,sub_zero] using he z y hy

include hs vol hj in
theorem harmonic_arch_level_total {ι : Type} (Q : ι → Submodule ℂ H)
    (spec : HarmonicSpectrum (R) (W) Q) (N : Ideal (𝓞 F))
    (z : H) (hz : z ∈ KLFixed ν (harmonicArchSpace ν n) N)
    (ho : ∀ i, ∀ y ∈ KLFixed ν (harmonicArchSpace ν n ⊓ Q i) N, ⟪z,y⟫_ℂ = 0) :
    z = 0 := by
  have hm (g : G) (x : H) : R g (R g⁻¹ x) = x := by
    rw [← traceRight_mul,mul_inv_cancel,traceRight_one]
  apply spec.total z (harmonic_arch_cusp ν n ξ hs vol j hj hz.1)
  intro i y hy
  obtain ⟨p,hp,he,hr⟩ := harmonic_spectral_projection (R) (W) Q hm spec i
  have hw : p z ∈ KLFixed ν (harmonicArchSpace ν n ⊓ Q i) N := by
    refine ⟨⟨harmonic_arch_intertwine ν n p (fun a x => (hr (1,a) x).symm) z hz.1,hp z⟩,?_⟩
    intro a ha
    rw [← hr,hz.2 a ha]
  have hzero : p z = 0 := by
    have h' := he z (p z) (hp z)
    rw [inner_sub_left,ho i _ hw,zero_sub,neg_eq_zero] at h'
    exact inner_self_eq_zero.mp h'
  simpa only [hzero,sub_zero] using he z y hy

end QuadraticTwists.Hilbert.Hecke
