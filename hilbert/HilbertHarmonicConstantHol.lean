import HilbertHarmonicArchRealization
import HilbertTTCuspContinuity
import Mathlib.Analysis.Complex.Liouville

/-! §24, v1 lines 5514–5515. Holomorphy of normalized constant terms
and the single-place growth obstruction to cuspidality. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Set Metric
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

theorem harmonic_integral_hol {Y : Type} [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (f : ℂ → Y → ℂ)
    (hm : ∀ z, AEStronglyMeasurable (f z) μ)
    (hd : ∀ y, DifferentiableOn ℂ (fun z => f z y) harmonicUpper)
    (hb : ∀ K : Set ℂ, IsCompact K → K ⊆ harmonicUpper →
      ∃ C : ℝ, ∀ z ∈ K, ∀ y, ‖f z y‖ ≤ C) :
    DifferentiableOn ℂ (fun z => ∫ y, f z y ∂μ) harmonicUpper := by
  have ho : IsOpen harmonicUpper := isOpen_lt continuous_const
    (continuous_const.add Complex.continuous_im)
  intro z hz
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
  have hsub : closedBall z (r/2) ⊆ harmonicUpper :=
    (closedBall_subset_ball (by linarith : r/2 < r)).trans hu
  obtain ⟨C,hC⟩ := hb _ (isCompact_closedBall z _) hsub
  have h4 : 0 < r/4 := by positivity
  let D := fun w y => deriv (fun x => f x y) w
  have hD : AEStronglyMeasurable (D z) μ := by
    apply aestronglyMeasurable_of_tendsto_ae (f:=fun w y => slope (fun x => f x y) z w)
      (𝓝[≠] z)
    · intro w
      simp only [slope_def_field]
      simp only [div_eq_mul_inv]
      exact ((hm w).sub (hm z)).mul aestronglyMeasurable_const
    exact Eventually.of_forall fun y =>
      hasDerivAt_iff_tendsto_slope.mp ((hd y).differentiableAt (ho.mem_nhds hz)).hasDerivAt
  have hball (w : ℂ) (hw : w ∈ ball z (r/4)) : closedBall w (r/4) ⊆ closedBall z (r/2) := by
    intro x hx
    rw [mem_closedBall] at hx ⊢
    rw [mem_ball] at hw
    linarith [dist_triangle x w z]
  have hi : Integrable (f z) μ := (integrable_const C).mono' (hm z)
    (Eventually.of_forall (hC z (mem_closedBall_self (by positivity))))
  have hp := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=f) (F':=D)
    (bound:=fun _ => C/(r/4)) h4 (Eventually.of_forall hm) hi hD
    (Eventually.of_forall fun y w hw =>
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le h4
        ((hd y).mono (closure_ball_subset_closedBall.trans ((hball w hw).trans hsub))).diffContOnCl
        (fun x hx => hC x (hball w hw (sphere_subset_closedBall hx)) y))
    (integrable_const _) (Eventually.of_forall fun y w hw =>
      ((hd y).differentiableAt (ho.mem_nhds (hsub (hball w hw
        (mem_closedBall_self h4.le))))).hasDerivAt)
  exact hp.2.differentiableAt.differentiableWithinAt

theorem harmonic_horizontal_const (f : ℂ → ℂ) (hd : DifferentiableOn ℂ f harmonicUpper)
    (he : ∀ z ∈ harmonicUpper, ∀ x : ℝ, f (z+x) = f z) {s : ℂ}
    (hs : s ∈ harmonicUpper) : f s = f 0 := by
  have ho : IsOpen harmonicUpper := isOpen_lt continuous_const
    (continuous_const.add Complex.continuous_im)
  have hc : Convex ℝ harmonicUpper := by
    have h : harmonicUpper = {z : ℂ | -1 < Complex.im z} := by
      ext z
      change 0 < 1+z.im ↔ -1 < z.im
      constructor <;> intro h <;> linarith
    rw [h]
    exact convex_halfSpace_gt Complex.imCLM.toLinearMap.isLinear _
  refine ho.is_const_of_deriv_eq_zero hc.isPreconnected hd ?_ hs
    (show 0 < 1+(0:ℂ).im by simp)
  intro z hz
  have h := (hd.differentiableAt (ho.mem_nhds hz)).hasDerivAt
  have h' : HasDerivAt (fun w : ℂ => f (z+w)) (deriv f z) (↑(0:ℝ) : ℂ) := by
    simpa using h.comp_of_eq (0:ℂ) ((hasDerivAt_id (0:ℂ)).const_add z) (by simp)
  have h'' : HasDerivAt (fun _ : ℝ => f z) (deriv f z) 0 := by
    simpa only [he z hz] using h'.comp_ofReal
  exact h''.unique (hasDerivAt_const 0 _)

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper hHaar adelicMeas adelicBorel fieldMeas addA
  axisAction axisConst axisMeas axisInv
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "ι" => algebraMap F A
local notation "G" => TraceGroup F
local notation "q" => leftProjection (MonoidHom.range (diagonalPGL F))

variable (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    {S : Set (AdeleRing (𝓞 F) F)} (hs : IsAddFundamentalDomain F S ξ)
    (vol : (ξ.restrict S).real Set.univ = 1)
    (n : InfinitePlace F → ℕ) (φ : TraceQuotient F → ℂ) (hφ : Continuous φ)
    (hp : harmonicArchPoint n φ) (j : InfinitePlace F) (g : TraceGroup F)

local notation "D" => (fun s : ℂ => ((1,Pi.mulSingle j (harmonicAffine s)⁻¹) : TraceGroup F))
local notation "b" => (fun s : ℂ => ((Real.sqrt (1+Complex.im s):ℂ)^(n j+1))⁻¹)

include hs vol hφ hp in
theorem harmonic_constant_hol :
    DifferentiableOn ℂ (fun s => b s * ttConstantTerm ξ φ S (g * D s)) harmonicUpper := by
  letI : T2Space A := by
    unfold AdeleRing InfiniteAdeleRing IsDedekindDomain.FiniteAdeleRing
    infer_instance
  letI : IsFiniteMeasure (ξ.restrict S) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,volume_one_iff.mp vol]
    exact ENNReal.one_lt_top⟩
  let f := fun s (x : A) => b s * φ (q (axisUnipotent x * (g * D s)))
  have eq : (fun s => b s * ttConstantTerm ξ φ S (g * D s)) =
      fun s => ∫ x, f s x ∂ξ.restrict S := by
    funext s
    simp only [f,ttConstantTerm,integral_const_mul]
  rw [eq]
  apply harmonic_integral_hol
  · intro z
    exact aestronglyMeasurable_const.mul ((tt_constant_continuous ξ hs vol φ hφ).2 (g * D z)).aestronglyMeasurable
  · intro x
    simpa only [quotientRight_project,mul_assoc] using (hp j (q (axisUnipotent x * g))).2
  intro K hK hsub
  have he (a : F) (x y : A) : a +ᵥ (x+y) = (a +ᵥ x)+y := (add_assoc (ι a) x y).symm
  obtain ⟨J,hJ,hcover⟩ := periodic_cover hs vol he
  have ha : Continuous (fun s : ↥harmonicUpper => D s.val) := by
    apply continuous_const.prodMk
    apply continuous_pi
    intro k
    by_cases h : k = j
    · subst k
      simp only [Pi.mulSingle_eq_same]
      exact harmonic_affine_cont.inv
    simp only [Pi.mulSingle_eq_of_ne h]
    exact continuous_const
  have hD : ContinuousOn D harmonicUpper := continuousOn_iff_continuous_restrict.mpr ha
  have hb : ContinuousOn b harmonicUpper := by
    refine ContinuousOn.inv₀ ?_ (fun z hz => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (show 0 < 1+z.im from hz)).ne'))
    fun_prop
  have hu : Continuous (axisUnipotent (F:=F)) := axisFinite_cont.prodMk axisReal_cont
  have hc : ContinuousOn (fun p : ℂ × A => f p.1 p.2) (K ×ˢ J) :=
    (hb.comp continuous_fst.continuousOn (fun _ h => hsub h.1)).mul
      ((hφ.comp (leftProjection_cont _)).comp_continuousOn
        ((hu.comp continuous_snd).continuousOn.mul (continuousOn_const.mul
          (hD.comp continuous_fst.continuousOn (fun _ h => hsub h.1)))))
  obtain ⟨C,hC⟩ := (hK.prod hJ).exists_bound_of_continuousOn hc
  refine ⟨C,fun z hz x => ?_⟩
  obtain ⟨a,ha'⟩ := hcover x
  have e : f z (a +ᵥ x) = f z x := congrArg (fun t => b z * φ t) (tt_fourier_period (g * D z) a x)
  rw [← e]
  exact hC (z,a +ᵥ x) ⟨hz,ha'⟩

variable (shift : ∀ s ∈ harmonicUpper, ∀ x : ℝ,
    ttConstantTerm ξ φ S (g * (1,Pi.mulSingle j (harmonicAffine (s+x))⁻¹)) =
      ttConstantTerm ξ φ S (g * (1,Pi.mulSingle j (harmonicAffine s)⁻¹)))

include hs vol hφ hp shift in
theorem harmonic_constant_growth {s : ℂ} (hu : s ∈ harmonicUpper) :
    ttConstantTerm ξ φ S (g * D s) =
      (Real.sqrt (1+s.im):ℂ)^(n j+1) * ttConstantTerm ξ φ S g := by
  have e := harmonic_horizontal_const _ (harmonic_constant_hol ξ hs vol n φ hφ hp j g)
    (fun z hz x => by simp only [shift z hz x,Complex.add_im,Complex.ofReal_im,add_zero]) hu
  have h0 : D 0 = 1 := by
    simp [harmonic_affine_origin]
  simp only [h0,mul_one,Complex.zero_im,add_zero,Real.sqrt_one,Complex.ofReal_one,
    one_pow,inv_one,one_mul] at e
  rw [← e,mul_inv_cancel_left₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (show 0 < 1+s.im from hu)).ne'))]

include hs vol hφ hp shift in
theorem harmonic_constant_vanish (d : ℕ) (hd : d < n j+1) (C : ℝ)
    (bound : ∀ᶠ u : ℝ in atTop,
      ‖ttConstantTerm ξ φ S (g * D (((u^2-1:ℝ):ℂ)*Complex.I))‖ ≤ C * u^d) :
    ttConstantTerm ξ φ S g = 0 := by
  by_contra hz
  have ha := norm_pos_iff.mpr hz
  obtain ⟨u,hu,h1,h2⟩ := (bound.and ((eventually_ge_atTop (1:ℝ)).and
    (eventually_gt_atTop (C / ‖ttConstantTerm ξ φ S g‖)))).exists
  have hu' : 0 < u := zero_lt_one.trans_le h1
  let s := ((u^2-1:ℝ):ℂ)*Complex.I
  have he : 1+s.im = u^2 := by
    simp only [s,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,
      Complex.I_re,mul_one,zero_mul,add_zero]
    ring
  have hs' : s ∈ harmonicUpper := show 0 < 1+s.im from he.symm ▸ sq_pos_of_pos hu'
  change ‖ttConstantTerm ξ φ S (g * D s)‖ ≤ C * u^d at hu
  rw [harmonic_constant_growth ξ hs vol n φ hφ hp j g shift hs',he,Real.sqrt_sq hu'.le,
    norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hu'.le] at hu
  have ht := mul_lt_mul_of_pos_right ((div_lt_iff₀ ha).mp h2) (pow_pos hu' d)
  have hv := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (Nat.succ_le_of_lt hd)) ha.le
  rw [pow_succ] at hv
  exact (not_lt_of_ge hu) (ht.trans_le ((show
    u * ‖ttConstantTerm ξ φ S g‖ * u^d = u^d * u * ‖ttConstantTerm ξ φ S g‖ by ring).le.trans hv))

end QuadraticTwists.Hilbert.Hecke
