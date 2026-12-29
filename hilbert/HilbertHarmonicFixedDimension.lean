import HilbertHarmonicArchCusp
import HilbertTraceCovolume
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! §24, v1 lines 5517–5518. Derive finite dimension at every nonzero level from
individual bounds on the corresponding continuous holomorphic cusp forms. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open scoped Classical InnerProductSpace BoundedContinuousFunction
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

section
variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Y} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (W : Submodule ℂ (Lp ℂ 2 μ)) (rep : ContinuousReps W)

/-- Closed graph turns separate bounds for each vector into one bound for all evaluations. -/
theorem harmonic_evaluation_uniform [CompleteSpace W]
    (bounded : ∀ z : W, ∃ C : ℝ, ∀ y, ‖evaluation W rep y z‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y (z : W), ‖evaluation W rep y z‖ ≤ C * ‖z‖ := by
  choose B hB using bounded
  let T : W →ₗ[ℂ] (Y →ᵇ ℂ) := {
    toFun := fun z => BoundedContinuousFunction.ofNormedAddCommGroup
      (fun y => evaluation W rep y z) (evaluation_cont W rep z) (B z) (hB z)
    map_add' := fun v w => BoundedContinuousFunction.ext fun y =>
      map_add (evaluation W rep y) v w
    map_smul' := fun c v => BoundedContinuousFunction.ext fun y =>
      map_smul (evaluation W rep y) c v }
  let J : (Y →ᵇ ℂ) →L[ℂ] Lp ℂ 2 μ := BoundedContinuousFunction.toLp 2 μ ℂ
  have iden (z : W) : J (T z) = z.val := by
    apply Lp.ext
    exact (BoundedContinuousFunction.coeFn_toLp 2 μ ℂ (T z)).trans
      (Filter.EventuallyEq.symm (evaluation_ae W rep z))
  have hc : Continuous T := by
    apply T.continuous_of_seq_closed_graph
    intro u v f hu hf
    apply BoundedContinuousFunction.toLp_injective (p:=2) (𝕜:=ℂ) μ
    change J f = J (T v)
    rw [iden]
    exact tendsto_nhds_unique_of_eventuallyEq ((J.continuous.tendsto _).comp hf)
      ((continuous_subtype_val.tendsto _).comp hu) (Eventually.of_forall fun i => iden (u i))
  let L : W →L[ℂ] (Y →ᵇ ℂ) := ⟨T,hc⟩
  obtain ⟨C,hC,hl⟩ := L.bound
  exact ⟨C,hC.le,fun y z => ((L z).norm_coe_le_norm y).trans (hl z)⟩

omit [BorelSpace Y] in
/-- Integrating the pointwise Bessel bound controls every finite orthonormal family. -/
theorem harmonic_evaluation_card [CompleteSpace W] {C : ℝ} (hc : 0 ≤ C)
    (he : ∀ y (z : W), ‖evaluation W rep y z‖ ≤ C * ‖z‖)
    {ι : Type} (u : ι → W) (hu : Orthonormal ℂ u) (s : Finset ι) :
    (s.card : ℝ) ≤ C^2 * μ.real Set.univ := by
  let f := fun i y => ‖evaluation W rep y (u i)‖^2
  have mass (i : ι) : (∫ y, f i y ∂μ) = 1 := by
    have unit : ⟪(u i).val,(u i).val⟫_ℂ = 1 := by
      change ⟪u i,u i⟫_ℂ = 1
      rw [orthonormal_iff_ite.mp hu,if_pos rfl]
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal,Complex.ofReal_one,← unit,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [evaluation_ae W rep (u i)] with y hy
    change (u i).val y = evaluation W rep y (u i) at hy
    rw [inner_self_eq_norm_sq_to_K,hy]
    simp [f]
  have hi (i) : Integrable (f i) μ := by
    have h : MemLp (fun y => evaluation W rep y (u i)) 2 μ :=
      MemLp.ae_eq (evaluation_ae W rep (u i)) (Lp.memLp (u i).val)
    exact h.norm.integrable_sq
  have pt (y : Y) : ∑ i ∈ s, f i y ≤ C^2 := by
    let L := (evaluation W rep y).mkContinuous C (he y)
    let v := (InnerProductSpace.toDual ℂ W).symm L
    have hv : ‖v‖ ≤ C := by
      unfold v
      rw [LinearIsometryEquiv.norm_map]
      exact LinearMap.mkContinuous_norm_le _ hc (he y)
    have eq (i) : f i y = ‖⟪u i,v⟫_ℂ‖^2 := by
      have h : ⟪v,u i⟫_ℂ = evaluation W rep y (u i) :=
        InnerProductSpace.toDual_symm_apply (y:=L)
      rw [norm_inner_symm,h]
    simp_rw [eq]
    exact (hu.sum_inner_products_le v).trans (pow_le_pow_left₀ (norm_nonneg _) hv _)
  have h := integral_mono (integrable_finset_sum s (fun i _ => hi i))
    (integrable_const (μ:=μ) (C^2)) pt
  rw [integral_finset_sum s (fun i _ => hi i),integral_const,smul_eq_mul,mul_comm] at h
  simpa only [mass,Finset.sum_const, nsmul_eq_mul,mul_one] using h

/-- The Hilbert basis must have a finite index set. -/
theorem harmonic_bounded_dimension (closed : IsClosed (W : Set (Lp ℂ 2 μ)))
    (bounded : ∀ z : W, ∃ C : ℝ, ∀ y, ‖evaluation W rep y z‖ ≤ C) :
    FiniteDimensional ℂ W := by
  letI : CompleteSpace W := closed.completeSpace_coe
  obtain ⟨C,hc,he⟩ := harmonic_evaluation_uniform W rep bounded
  obtain ⟨I,b,_⟩ := exists_hilbertBasis ℂ W
  haveI : Finite I := by
    by_contra h
    letI : Infinite I := not_finite_iff_infinite.mp h
    obtain ⟨n,hn⟩ := exists_nat_gt (C^2 * μ.real Set.univ)
    obtain ⟨s,hs⟩ := Infinite.exists_subset_card_eq I n
    have bnd := harmonic_evaluation_card W rep hc he b b.orthonormal s
    rw [hs] at bnd
    exact not_le_of_gt hn bnd
  letI := Fintype.ofFinite I
  exact FiniteDimensional.of_fintype_basis b.toOrthonormalBasis.toBasis
end

/-- The normalized affine orbits converge locally uniformly in the Hilbert norm. -/
theorem harmonic_orbit_limit {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] (n : ℕ) (ρ : RealPGL → X ≃ₗᵢ[ℂ] X) {u : ℕ → X} {v : X}
    (hu : Tendsto u atTop (𝓝 v))
    (hd : ∀ i, DifferentiableOn ℂ (harmonicHolOrbit n ρ (u i)) harmonicUpper) :
    DifferentiableOn ℂ (harmonicHolOrbit n ρ v) harmonicUpper := by
  have ho : IsOpen harmonicUpper := isOpen_lt continuous_const
    (continuous_const.add Complex.continuous_im)
  let a := fun s : ℂ => ((Real.sqrt (1+s.im):ℂ)^(n+1))⁻¹
  have hc : ContinuousOn a harmonicUpper := by
    apply ContinuousOn.inv₀
    · fun_prop
    exact fun s hs => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (show 0 < 1+s.im from hs)).ne')
  have ht : TendstoLocallyUniformlyOn (fun i => harmonicHolOrbit n ρ (u i))
      (harmonicHolOrbit n ρ v) atTop harmonicUpper := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact ho]
    intro K hK hk
    obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (hc.mono hK)
    have lim : Tendsto (fun i => B * dist v (u i)) atTop (𝓝 0) := by
      simpa only [dist_self,mul_zero] using ((tendsto_const_nhds (x:=v)).dist hu).const_mul B
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [lim.eventually (gt_mem_nhds hε)] with i hi s hs
    unfold harmonicHolOrbit
    rw [dist_smul₀,LinearIsometryEquiv.dist_map]
    exact (mul_le_mul_of_nonneg_right (hB s hs) dist_nonneg).trans_lt hi
  exact ht.differentiableOn (Eventually.of_forall hd) ho

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar adelicMeas adelicBorel fieldMeas addA
  axisAction axisConst axisMeas axisInv finitePGLHaar_isHaar
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
    (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
local notation "Ω" => traceVolume (finitePGLHaar F) η
local notation "R" => traceRight (finitePGLHaar F) η
local notation "Λ" => MonoidHom.range (diagonalPGL F)

theorem harmonic_level_closed (n : InfinitePlace F → ℕ) (J : Ideal (𝓞 F)) :
    IsClosed (KLFixed η (harmonicArchSpace η n) J : Set (Lp ℂ 2 Ω)) := by
  apply IsSeqClosed.isClosed
  intro u v hu hv
  change ∀ i, u i ∈ KLFixed η (harmonicArchSpace η n) J at hu
  constructor
  · intro j
    constructor
    · intro θ
      let g : TraceGroup F := (1,Pi.mulSingle j (realClass (klRotation θ)))
      exact tendsto_nhds_unique_of_eventuallyEq (((R g).continuous.tendsto v).comp hv)
        (hv.const_smul (Complex.exp (θ*Complex.I)^(n j+1)))
        (Eventually.of_forall fun i => ((hu i).1 j).1 θ)
    exact harmonic_orbit_limit (n j) (fun g => R (1,Pi.mulSingle j g)) hv
      (fun i => ((hu i).1 j).2)
  intro g hg
  exact tendsto_nhds_unique_of_eventuallyEq (((R (g,1)).continuous.tendsto v).comp hv)
    hv (Eventually.of_forall fun i => (hu i).2 g hg)

/-- The sole pointwise estimate is individual boundedness on the quotient for each
continuous square-integrable holomorphic form of the given level with zero constant term. -/
theorem harmonic_fixed_dimension (H : ℕ → InfinitePlace F → ℕ) (hh : ∀ k j, 2 ≤ H k j)
    (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    {S : Set (AdeleRing (𝓞 F) F)} (hs : IsAddFundamentalDomain F S ξ)
    (ha : ξ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
    (finite : IsFiniteMeasure Ω)
    (bound : ∀ k, ∀ J : Ideal (𝓞 F), J ≠ 0 → ∀ φ : TraceQuotient F → ℂ,
      Continuous φ → MemLp φ 2 Ω → harmonicArchPoint (fun j => 2*H k j-1) φ →
      (∀ a ∈ KLLevelSet J, ∀ y, φ (quotientRight Λ (a,1) y) = φ y) →
      (∀ g, ttConstantTerm ξ φ S g = 0) → ∃ C : ℝ, ∀ y, ‖φ y‖ ≤ C) :
    ∀ k, ∀ J : Ideal (𝓞 F), J ≠ 0 → FiniteDimensional ℂ
      (KLFixed η (harmonicArchSpace η (fun j => 2*H k j-1)) J) := by
  intro k J hJ
  let n := fun j => 2*H k j-1
  let W := KLFixed η (harmonicArchSpace η n) J
  let rep := harmonic_level_reps η n J hJ
  letI : BorelSpace (TraceQuotient F) := leftProjection_borel Λ
  letI : IsFiniteMeasure Ω := finite
  apply harmonic_bounded_dimension W rep (harmonic_level_closed η n J)
  intro z
  let v : harmonicFiniteSmooth η n := ⟨z.val,harmonic_level_incl η n J hJ z.property⟩
  let φ := harmonicRealization η n v
  have ae : ⇑z.val =ᵐ[Ω] φ := harmonic_realization_ae η n v
  have vol : (ξ.restrict S).real Set.univ = 1 := by
    simp [measureReal_def,trace_domain_mass_one ξ ha hs]
  let j : InfinitePlace F := Classical.arbitrary _
  have hj : 1 < n j+1 := by have := hh k j; unfold n; omega
  obtain ⟨C,hC⟩ := bound k J hJ φ φ.continuous (MemLp.ae_eq ae (Lp.memLp z.val))
    (harmonic_realization_point η n v) ((harmonic_realization_level η n J v).mp z.property)
    (harmonic_realization_cusp ξ hs vol η n j hj v)
  have eq := evaluation_unique W rep z φ.continuous ae
  exact ⟨C,fun y => (congrArg norm (congrFun eq y)).le.trans (hC y)⟩

end QuadraticTwists.Hilbert.Hecke
