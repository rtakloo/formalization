import HilbertHarmonicArchRealization
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! §24, v1 lines 5494–5504. Reverse the passage to pointwise weight
identities on the finite-volume quotient. Cauchy estimates bound the
slopes of the representatives uniformly on a small disk. Integrating
the squared error gives differentiation in the Hilbert norm. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Set Metric
open scoped Classical InnerProductSpace Topology
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

section
variable {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]

/-- A bound on representatives near the limiting parameter suffices.
Their exceptional sets for agreement with the L² classes may vary. -/
theorem harmonic_l2_bounded_limit {l : Filter ℂ} [l.IsCountablyGenerated]
    (v : ℂ → Lp ℂ 2 μ) (u : Lp ℂ 2 μ) (f : ℂ → Y → ℂ) (g : Y → ℂ)
    (hf : ∀ w, ⇑(v w) =ᵐ[μ] f w) (hg : ⇑u =ᵐ[μ] g)
    (C : ℝ) (bound : ∀ᶠ w in l, ∀ y, ‖f w y - g y‖ ≤ C)
    (lim : ∀ y, Tendsto (fun w => f w y) l (𝓝 (g y))) :
    Tendsto v l (𝓝 u) := by
  let err := fun w y => ‖f w y - g y‖ ^ 2
  have rep (w) : ⇑(v w - u) =ᵐ[μ] f w - g :=
    (Lp.coeFn_sub _ _).trans ((hf w).sub hg)
  have meas (w) : AEStronglyMeasurable (err w) μ := by
    have h := (Lp.aestronglyMeasurable (v w - u)).congr (rep w)
    exact (h.norm.aemeasurable.pow_const (2:ℕ)).aestronglyMeasurable
  have sq (w) : (∫ y, err w y ∂μ) = ‖v w - u‖^2 := by
    have hv : ⟪v w - u,v w - u⟫_ℂ = ((‖v w - u‖^2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow]
      exact inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (v w - u)
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal,← hv,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [rep w] with y hy
    change (v w - u) y = f w y - g y at hy
    rw [inner_self_eq_norm_sq_to_K,hy]
    simp [err]
  have conv : Tendsto (fun w => ∫ y, err w y ∂μ) l (𝓝 (∫ _ : Y, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C^2)
      (Eventually.of_forall meas) ?_ (integrable_const _) ?_
    · filter_upwards [bound] with w hw
      filter_upwards with y
      rw [Real.norm_of_nonneg (show 0 ≤ err w y from sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hw y) 2
    filter_upwards with y
    simpa only [err,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using
      (((lim y).sub_const (g y)).norm.pow (2:ℕ))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [sq,integral_zero,Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using conv.sqrt

/-- Pointwise holomorphy with a common bound on each compact disk
gives strong holomorphy of the L²-valued function. -/
theorem harmonic_l2_hol {U : Set ℂ} (ho : IsOpen U)
    (v : ℂ → Lp ℂ 2 μ) (f : ℂ → Y → ℂ) (rep : ∀ w, ⇑(v w) =ᵐ[μ] f w)
    (hd : ∀ y, DifferentiableOn ℂ (fun w => f w y) U)
    (hb : ∀ K : Set ℂ, IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ w ∈ K, ∀ y, ‖f w y‖ ≤ C) :
    DifferentiableOn ℂ v U := by
  intro z hz
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
  have hsub : closedBall z (r/2) ⊆ U :=
    (closedBall_subset_ball (by linarith : r/2 < r)).trans hu
  obtain ⟨C,hC⟩ := hb _ (isCompact_closedBall z _) hsub
  have h4 : 0 < r/4 := by positivity
  have hball (w : ℂ) (hw : w ∈ ball z (r/4)) : closedBall w (r/4) ⊆ closedBall z (r/2) := by
    intro x hx
    rw [mem_closedBall] at hx ⊢
    rw [mem_ball] at hw
    linarith [dist_triangle x w z]
  have diff (y) (w) (hw : w ∈ ball z (r/4)) : DifferentiableAt ℂ (fun x => f x y) w :=
    (hd y).differentiableAt (ho.mem_nhds (hsub (hball w hw (mem_closedBall_self h4.le))))
  have est (y) (w) (hw : w ∈ ball z (r/4)) :
      ‖deriv (fun x => f x y) w‖ ≤ C/(r/4) :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le h4
      ((hd y).mono (closure_ball_subset_closedBall.trans ((hball w hw).trans hsub))).diffContOnCl
      (fun x hx => hC x (hball w hw (sphere_subset_closedBall hx)) y)
  let D := fun y => deriv (fun x => f x y) z
  let S := fun w y => slope (fun x => f x y) z w
  have hs (w) : ⇑(slope v z w) =ᵐ[μ] S w := by
    rw [slope_def_module]
    have e := (Lp.coeFn_sub (v w) (v z)).trans ((rep w).sub (rep z))
    exact (Lp.coeFn_smul _ _).trans (e.const_smul (w-z)⁻¹)
  have lim (y) : Tendsto (fun w => S w y) (𝓝[≠] z) (𝓝 (D y)) :=
    hasDerivAt_iff_tendsto_slope.mp (diff y z (mem_ball_self h4)).hasDerivAt
  have hm : AEStronglyMeasurable D μ :=
    aestronglyMeasurable_of_tendsto_ae (f:=S) (𝓝[≠] z)
      (fun w => (Lp.aestronglyMeasurable (slope v z w)).congr (hs w))
      (Eventually.of_forall lim)
  have hD : MemLp D 2 μ := MemLp.of_bound hm (C/(r/4))
    (Eventually.of_forall fun y => est y z (mem_ball_self h4))
  have der : HasDerivAt v (hD.toLp D) z := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    refine harmonic_l2_bounded_limit μ (slope v z) _ S D hs hD.coeFn_toLp
      (C/(r/4) + C/(r/4)) ?_ lim
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z h4),
      self_mem_nhdsWithin] with w hw hn
    intro y
    have ne : w ≠ z := hn
    refine (norm_sub_le _ _).trans (add_le_add ?_ (est y z (mem_ball_self h4)))
    unfold S
    rw [slope_def_field,norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr ne))).mpr
      ((convex_ball z (r/4)).norm_image_sub_le_of_norm_deriv_le (diff y) (est y)
        (mem_ball_self h4) hw)
  exact der.differentiableAt.differentiableWithinAt
end

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable
  traceQuotientHausdorff traceQuotientOpens trace_product_haar trace_product_right
  traceVolume_finite traceVolume_openPos

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
    (ν : InfinitePlace F → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
    (n : InfinitePlace F → ℕ)
local notation "Ω" => traceVolume (finitePGLHaar F) ν
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)
local notation "R" => traceRight (finitePGLHaar F) ν
local notation "Λ" => MonoidHom.range (diagonalPGL F)
local notation "Q" => TraceQuotient F

/-- Converse to harmonic_arch_point for bounded functions on the finite-volume quotient. -/
theorem harmonic_point_arch (finite : IsFiniteMeasure Ω)
    (φ : Q → ℂ) (bound : ∃ C : ℝ, ∀ y, ‖φ y‖ ≤ C)
    (hp : harmonicArchPoint n φ) (z : H) (ha : ⇑z =ᵐ[Ω] φ) :
    z ∈ harmonicArchSpace ν n := by
  letI := finite
  obtain ⟨C,hC⟩ := bound
  have trans (g : TraceGroup F) :
      ⇑(R g z) =ᵐ[Ω] fun y => φ (quotientRight Λ g y) := by
    have h : MeasurePreserving (quotientRight Λ g) Ω Ω :=
      quotientRight_preserving Λ ((finitePGLHaar F).prod (Measure.pi ν)) g
    filter_upwards [traceRight_ae (finitePGLHaar F) ν g z,h.quasiMeasurePreserving.ae ha] with y h₁ h₂
    exact h₁.trans h₂
  intro j
  constructor
  · intro θ
    apply Lp.ext
    let c := Complex.exp (θ*Complex.I)^(n j+1)
    filter_upwards [trans (1,Pi.mulSingle j (realClass (klRotation θ))),
      (Lp.coeFn_smul c z).trans (ha.const_smul c)] with y h₁ h₂
    exact h₁.trans (((hp j y).1 θ).trans h₂.symm)
  let A := fun s : ℂ => ((1,Pi.mulSingle j (harmonicAffine s)⁻¹) : TraceGroup F)
  let b := fun s : ℂ => (((Real.sqrt (1+s.im):ℂ)^(n j+1))⁻¹)
  let f := fun (s : ℂ) y => b s * φ (quotientRight Λ (A s) y)
  have ho : IsOpen harmonicUpper := isOpen_lt continuous_const
    (continuous_const.add Complex.continuous_im)
  refine harmonic_l2_hol Ω ho _ f ?_ (fun y => (hp j y).2) ?_
  · intro s
    exact (Lp.coeFn_smul (b s) (R (A s) z)).trans ((trans (A s)).const_smul (b s))
  intro K hK hsub
  have hb : ContinuousOn b harmonicUpper := by
    refine ContinuousOn.inv₀ ?_ (fun s hs => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (show 0 < 1+s.im from hs)).ne'))
    fun_prop
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (hb.mono hsub)
  refine ⟨M * max C 0,?_⟩
  intro w hw y
  unfold f
  rw [norm_mul]
  exact mul_le_mul (hM w hw) ((hC _).trans (le_max_left _ _)) (norm_nonneg _)
    ((norm_nonneg _).trans (hM w hw))

/-- Lift a bounded continuous form with the prescribed weight and finite
level to the actual KL fixed space. The realization agrees everywhere. -/
theorem harmonic_point_level (finite : IsFiniteMeasure Ω)
    (N : Ideal (𝓞 F)) (hn : N ≠ 0)
    (φ : Q → ℂ) (hc : Continuous φ) (bound : ∃ C : ℝ, ∀ y, ‖φ y‖ ≤ C)
    (hp : harmonicArchPoint n φ)
    (fixed : ∀ a ∈ KLLevelSet N, ∀ y, φ (quotientRight Λ (a,1) y) = φ y) :
    ∃ z : harmonicFiniteSmooth ν n,
      z.val ∈ KLFixed ν (harmonicArchSpace ν n) N ∧ ⇑(harmonicRealization ν n z) = φ := by
  letI := finite
  have hφ : MemLp φ 2 Ω :=
    MemLp.of_bound hc.aestronglyMeasurable bound.choose (Eventually.of_forall bound.choose_spec)
  let u := hφ.toLp φ
  have hu : u ∈ KLFixed ν (harmonicArchSpace ν n) N := by
    refine ⟨harmonic_point_arch ν n finite φ bound hp u hφ.coeFn_toLp,?_⟩
    intro a ha
    apply Lp.ext
    have h : MeasurePreserving (quotientRight Λ (a,1)) Ω Ω :=
      quotientRight_preserving Λ ((finitePGLHaar F).prod (Measure.pi ν)) (a,1)
    filter_upwards [traceRight_ae (finitePGLHaar F) ν (a,1) u,
      h.quasiMeasurePreserving.ae hφ.coeFn_toLp,hφ.coeFn_toLp] with y hy hy' hy''
    exact hy.trans (hy'.trans ((fixed a ha y).trans hy''.symm))
  let z : harmonicFiniteSmooth ν n := ⟨u,harmonic_level_incl ν n N hn hu⟩
  exact ⟨z,hu,Measure.eq_of_ae_eq ((harmonic_realization_ae ν n z).symm.trans hφ.coeFn_toLp)
    (harmonicRealization ν n z).continuous hc⟩

end QuadraticTwists.Hilbert.Hecke
