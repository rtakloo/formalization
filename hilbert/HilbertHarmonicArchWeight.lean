import HilbertHarmonicArchRange
import HilbertRealRotation
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! §24, v1 lines 5512–5519. The real image of the convolution
operator has the prescribed rotation and lowest-weight equation.
Use complex differentiability of the normalized affine orbit at i,
with the derivative taken in the quotient Hilbert norm. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Complex Filter
open scoped Classical InnerProductSpace Topology
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

theorem harmonic_rot_kernel (n : ℕ) (ev : Even (n+1)) (θ : ℝ) (g : RealPGL) :
    exp (θ*I)^(n+1) * realTestPGL n ev (realClass (klRotation θ) * g) =
      realTestPGL n ev g := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective g
  have hd : (klRotation θ * a).val.det = a.val.det := by
    rw [Units.val_mul,Matrix.det_mul,show (klRotation θ).val.det = 1 from klRotation_det θ,one_mul]
  have he : realDen (klRotation θ * a).val = exp (θ*I) * realDen a.val := by
    rw [Units.val_mul,show (klRotation θ).val = klRotationMat θ from rfl]
    simp [realDen,klRotationMat,Matrix.mul_apply,Fin.sum_univ_two,exp_mul_I]
    ring_nf
    simp only [I_sq]
    ring
  unfold realDen at he
  rw [show QuotientGroup.mk a = realClass a from rfl,← map_mul,realTest_lift,realTest_lift,
    realProjector,realProjector,hd,he]
  split
  · rw [mul_pow (exp _),div_mul_eq_div_div,mul_div_assoc',mul_div_cancel₀ _ (pow_ne_zero _ (exp_ne_zero _))]
  rw [mul_zero]

def harmonicSlope : RealPGL → ℂ :=
  realDescend (fun M => if 0 < M.det then ((M 1 1:ℂ) - I * M 1 0) / realDen M else 0)
    (by
      intro M a
      simp only [Matrix.det_smul,Fintype.card_fin,mul_pos_iff_of_pos_left (sq_pos_of_ne_zero a.ne_zero)]
      split
      · have h : realDen (a.val • M) = (a.val:ℂ) * realDen M := by
          simp only [realDen,Matrix.smul_apply,smul_eq_mul,ofReal_mul]; ring
        rw [h,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,
          ofReal_mul,ofReal_mul,← mul_assoc I,mul_comm I, mul_assoc,← mul_sub,
          mul_div_mul_left _ _ (ofReal_ne_zero.mpr a.ne_zero)]
      rfl)

theorem harmonic_slope_cont : Continuous harmonicSlope := by
  apply (QuotientGroup.isQuotientMap_mk realScalars).continuous_iff.mpr
  change Continuous (fun a : RealMatˣ => if 0 < a.val.det then
    ((a.val 1 1:ℂ) - I * a.val 1 0) / realDen a.val else 0)
  have hv : Continuous (fun g : RealMatˣ => g.val) := Units.continuous_val
  have entry (i j : Fin 2) : Continuous (fun g : RealMatˣ => g.val i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hv)
  have det : Continuous (fun g : RealMatˣ => g.val.det) := by
    simp only [Matrix.det_fin_two]
    exact ((entry 0 0).mul (entry 1 1)).sub ((entry 0 1).mul (entry 1 0))
  apply continuous_iff_continuousAt.mpr
  intro a
  rcases lt_or_gt_of_ne (real_det_ne a) with h|h
  · refine (continuousAt_const (y := (0:ℂ))).congr ?_
    filter_upwards [det.continuousAt.eventually (gt_mem_nhds h)] with b hb
    exact (if_neg (not_lt.mpr (le_of_lt hb))).symm
  have hn := norm_pos_iff.mp ((den_compare h).1.trans_le (den_compare h).2.1)
  have c : Continuous (fun b : RealMatˣ => ((b.val 1 1:ℂ) - I * b.val 1 0)) := (continuous_ofReal.comp (entry 1 1)).sub (continuous_const.mul (continuous_ofReal.comp (entry 1 0)))
  have d : Continuous (fun b : RealMatˣ => realDen b.val) := 
    ((continuous_ofReal.comp (entry 0 1)).neg.add (continuous_ofReal.comp (entry 1 0))).add
      (continuous_const.mul ((continuous_ofReal.comp (entry 0 0)).add (continuous_ofReal.comp (entry 1 1))))
  refine (c.continuousAt.div d.continuousAt hn).congr ?_
  filter_upwards [det.continuousAt.eventually (lt_mem_nhds h)] with b hb
  exact (if_pos hb).symm

theorem harmonic_slope_bound (g : RealPGL) : ‖harmonicSlope g‖ ≤ 1 := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective g
  change ‖if 0 < a.val.det then ((a.val 1 1:ℂ) - I * a.val 1 0) / realDen a.val else 0‖ ≤ 1
  split
  · rename_i h
    rw [norm_div,div_le_one ((den_compare h).1.trans_le (den_compare h).2.1),
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),realDen_sq,Complex.sq_norm,Complex.normSq_apply]
    simp [frobSq]
    nlinarith [sq_nonneg (a.val 0 0),sq_nonneg (a.val 0 1)]
  simp

def harmonicAffineMat (s : ℂ) : RealMat := !![1,-s.re;0,1+s.im]

theorem harmonic_affine_det (s : ℂ) : (harmonicAffineMat s).det = 1+s.im := by
  simp [harmonicAffineMat,Matrix.det_fin_two]

/-- The inverse represents the translation taking i to i+s. -/
def harmonicAffine (s : ℂ) : RealPGL :=
  if h : 0 < 1+s.im then realClass (Matrix.GeneralLinearGroup.mkOfDetNeZero
    (harmonicAffineMat s) (by rw [harmonic_affine_det]; exact h.ne')) else 1

theorem harmonic_affine_kernel (n : ℕ) (ev : Even (n+1)) (s : ℂ) (hs : 0 < 1+s.im)
    (g : RealPGL) :
    realTestPGL n ev (harmonicAffine s * g) =
    ((Real.sqrt (1+s.im):ℂ)^(n+1)) *
      (((1+s*harmonicSlope g)⁻¹)^(n+1) * realTestPGL n ev g) := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective g
  rw [harmonicAffine,dif_pos hs,show QuotientGroup.mk a = realClass a from rfl,
    ← map_mul,realTest_lift,realTest_lift,Units.val_mul]
  let M := harmonicAffineMat s
  change realProjector n (M*a.val) = _
  have hM : M.det = 1+s.im := harmonic_affine_det s
  simp only [realProjector,realProjector,Matrix.det_mul,hM,mul_pos_iff_of_pos_left hs]
  split
  · rename_i h
    have hn := norm_pos_iff.mp ((den_compare h).1.trans_le (den_compare h).2.1)
    have he : realDen (M*a.val) = (1+s*harmonicSlope (realClass a))*realDen a.val := by
      have hq : harmonicSlope (realClass a) =
          ((a.val 1 1:ℂ) - I * a.val 1 0) / realDen a.val := if_pos h
      rw [hq,add_mul,one_mul,mul_assoc,div_mul_cancel₀ _ hn]
      conv_rhs => arg 2; lhs; rw [← re_add_im s]
      simp only [realDen,Matrix.mul_apply,Fin.sum_univ_two,show M 0 0 = 1 from rfl,show M 0 1 = -s.re from rfl,show M 1 0 = 0 from rfl,show M 1 1 = 1+s.im from rfl,ofReal_add,ofReal_mul,ofReal_one,ofReal_zero,ofReal_neg]
      linear_combination (s.im:ℂ)*(a.val 1 0:ℂ)*I_sq
    unfold realDen at he
    rw [he,Real.sqrt_mul hs.le,ofReal_mul,mul_pow (↑(Real.sqrt (1+s.im)):ℂ),mul_pow (1+s*harmonicSlope (realClass a)),inv_pow]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  simp

section
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

theorem harmonic_affine_ne {s : ℂ} (hs : ‖s‖ < 1/2) (g : RealPGL) :
    1/2 ≤ ‖1+s*harmonicSlope g‖ := by
  have h := norm_sub_norm_le (1:ℂ) (-s*harmonicSlope g)
  rw [neg_mul,norm_neg,norm_mul,norm_one,sub_neg_eq_add] at h
  nlinarith [harmonic_slope_bound g,norm_nonneg s]

theorem harmonic_affine_deriv (n : ℕ) (μ : Measure RealPGL)
    (B : RealPGL → X) (hb : Continuous B) (hi : Integrable B μ) :
    DifferentiableAt ℂ (fun s : ℂ =>
      ∫ g, ((1+s*harmonicSlope g)⁻¹)^(n+1) • B g ∂μ) 0 := by
  let F := fun (s : ℂ) (g : RealPGL) => ((1+s*harmonicSlope g)⁻¹)^(n+1) • B g
  let D := fun (s : ℂ) (g : RealPGL) =>
    (((n+1:ℕ):ℂ) * ((1+s*harmonicSlope g)⁻¹)^n * (-harmonicSlope g/(1+s*harmonicSlope g)^2)) • B g
  have hp : (0:ℝ) < 1/2 := by norm_num
  have h0 : Integrable (F 0) μ := by simpa [F] using hi
  have hd : Continuous (D 0) := by
    simp only [D,zero_mul,add_zero,inv_one,one_pow,mul_one,div_one]
    exact (continuous_const.mul harmonic_slope_cont.neg).smul hb
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=D) hp
    (by
      filter_upwards [Metric.ball_mem_nhds (0:ℂ) hp] with s hs
      rw [Metric.mem_ball,dist_zero_right] at hs
      have hc : Continuous (F s) := by
        exact (((continuous_const.add (continuous_const.mul harmonic_slope_cont)).inv₀
          (fun g => norm_pos_iff.mp (hp.trans_le (harmonic_affine_ne hs g)))).pow _).smul hb
      exact hc.aestronglyMeasurable)
    h0 hd.aestronglyMeasurable
    (by
      filter_upwards with g
      intro s hs
      rw [Metric.mem_ball,dist_zero_right] at hs
      have hl := harmonic_affine_ne hs g
      have he : ‖1+s*harmonicSlope g‖⁻¹ ≤ 2 := by
        simpa using inv_anti₀ hp hl
      simp only [D,norm_smul,norm_mul,norm_pow,norm_inv,norm_div,norm_neg,norm_natCast]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have he' : ‖harmonicSlope g‖/‖1+s*harmonicSlope g‖^2 ≤ 4 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [harmonic_slope_bound g]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he n)
        (by positivity)) he' (by positivity) (by positivity))
    (hi.norm.const_mul (((n+1:ℕ):ℝ) * 2^n * 4))
    (by
      filter_upwards with g
      intro s hs
      rw [Metric.mem_ball,dist_zero_right] at hs
      have hn := norm_pos_iff.mp (hp.trans_le (harmonic_affine_ne hs g))
      have hh : HasDerivAt (fun t : ℂ => 1+t*harmonicSlope g) (harmonicSlope g) s := by
        simpa using (((hasDerivAt_id' s).mul_const (harmonicSlope g)).const_add 1)
      simpa only [F,D,Nat.add_sub_cancel] using (((hh.inv hn).pow (n+1)).smul_const (B g)))
  exact h.2.differentiableAt
end

section
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (μ : Measure RealPGL) [μ.IsHaarMeasure] (n : ℕ) (ev : Even (n+1))
    (ρ : RealPGL → X ≃ₗᵢ[ℂ] X)
    (rep : ∀ g h v, ρ (g*h) v = ρ g (ρ h v)) (w : X)

local notation "Z" => (∫ g, realTestPGL n ev g • ρ g w ∂μ)

include rep in
theorem harmonic_image_rotation (θ : ℝ) :
    ρ (realClass (klRotation θ)) Z = exp (θ*I)^(n+1) • Z := by
  let a := realClass (klRotation θ)
  let B := fun g => realTestPGL n ev g • ρ g w
  have eq : ρ a Z = ∫ g, ρ a (B g) ∂μ :=
    ((ρ a).toLinearIsometry.integral_comp_comm (μ:=μ) B).symm
  rw [eq,← integral_mul_left_eq_self (μ:=μ) B a,← integral_smul]
  apply integral_congr_ae
  filter_upwards with g
  unfold B
  rw [map_smul,← rep,smul_smul,harmonic_rot_kernel]

include rep in
theorem harmonic_image_affine (s : ℂ) (hs : 0 < 1+s.im) :
    (((Real.sqrt (1+s.im):ℂ)^(n+1))⁻¹) • ρ (harmonicAffine s)⁻¹ Z =
      ∫ g, ((1+s*harmonicSlope g)⁻¹)^(n+1) • (realTestPGL n ev g • ρ g w) ∂μ := by
  let a := harmonicAffine s
  let B := fun g => realTestPGL n ev g • ρ g w
  have eq : ρ a⁻¹ Z = ∫ g, ρ a⁻¹ (B g) ∂μ :=
    ((ρ a⁻¹).toLinearIsometry.integral_comp_comm (μ:=μ) B).symm
  rw [eq,← integral_mul_left_eq_self (μ:=μ) (fun g => ρ a⁻¹ (B g)) a,← integral_smul]
  apply integral_congr_ae
  filter_upwards with g
  have hn : ((Real.sqrt (1+s.im):ℂ)^(n+1)) ≠ 0 :=
    pow_ne_zero _ (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne')
  unfold B
  rw [map_smul,← rep,inv_mul_cancel_left,harmonic_affine_kernel n ev s hs,
    ← mul_smul,inv_mul_cancel_left₀ hn,mul_smul]

include rep in
theorem harmonic_image_lowest (hc : ∀ v, Continuous (fun g => ρ g v))
    (hi : Integrable (realTestPGL n ev) μ) :
    DifferentiableAt ℂ (fun s : ℂ =>
      (((Real.sqrt (1+s.im):ℂ)^(n+1))⁻¹) • ρ (harmonicAffine s)⁻¹ Z) 0 := by
  have h := harmonic_affine_deriv n μ (fun g => realTestPGL n ev g • ρ g w)
    ((realTest_cont n ev).smul (hc w))
    (orbit_smul_integrable ρ hc (realTest_cont n ev) hi w)
  apply h.congr_of_eventuallyEq
  have hp : Continuous (fun s : ℂ => 1+s.im) := continuous_const.add continuous_im
  filter_upwards [hp.continuousAt (x:=0) |>.eventually (lt_mem_nhds (show 0 < 1+(0:ℂ).im by simp))] with s hs
  exact harmonic_image_affine μ n ev ρ rep w s hs

theorem harmonic_affine_product {s t : ℂ} (hs : 0 < 1+s.im) (ht : 0 < 1+t.im) :
    harmonicAffine (s + (↑(1+s.im):ℂ)*t) = harmonicAffine t * harmonicAffine s := by
  have h : 1+(s + (↑(1+s.im):ℂ)*t).im = (1+t.im)*(1+s.im) := by
    simp; ring
  rw [harmonicAffine,dif_pos (h.symm ▸ mul_pos ht hs),harmonicAffine,dif_pos ht,
    harmonicAffine,dif_pos hs,← map_mul]
  apply congrArg realClass
  apply Units.ext
  change harmonicAffineMat (s + (↑(1+s.im):ℂ)*t) = harmonicAffineMat t * harmonicAffineMat s
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [harmonicAffineMat,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

/-- The normalized orbit based at i, in the coordinate s = z - i. -/
def harmonicHolOrbit (n : ℕ) (ρ : RealPGL → X ≃ₗᵢ[ℂ] X) (v : X) (s : ℂ) :=
  (((Real.sqrt (1+s.im):ℂ)^(n+1))⁻¹) • ρ (harmonicAffine s)⁻¹ v

omit [CompleteSpace X] in
include rep in
theorem harmonic_affine_holomorphic (v : X)
    (d : DifferentiableAt ℂ (harmonicHolOrbit n ρ v) 0) :
    DifferentiableOn ℂ (harmonicHolOrbit n ρ v) {s | 0 < 1+s.im} := by
  intro s hs
  change 0 < 1+s.im at hs
  let y := 1+s.im
  have hy : (y:ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  let l := fun u : ℂ => (u-s)/(y:ℂ)
  have ls : l s = 0 := by simp [l]
  have dl : DifferentiableAt ℂ l s :=
    (differentiableAt_id.sub_const s).div_const _
  have h : DifferentiableAt ℂ (harmonicHolOrbit n ρ v) (l s) := ls.symm ▸ d
  let A := (ρ (harmonicAffine s)⁻¹).toContinuousLinearEquiv.toContinuousLinearMap
  have da := A.differentiableAt.comp s (h.comp s dl)
  apply DifferentiableAt.differentiableWithinAt
  apply (da.const_smul (((Real.sqrt y:ℂ)^(n+1))⁻¹)).congr_of_eventuallyEq
  have hp : ContinuousAt (fun u => 1+(l u).im) s :=
    continuousAt_const.add (continuous_im.continuousAt.comp dl.continuousAt)
  filter_upwards [hp.eventually (lt_mem_nhds (show 0 < 1+(l s).im by simp [ls]))] with u hu
  change 0 < 1+(l u).im at hu
  have e : s+(y:ℂ)*l u = u := by unfold l; rw [mul_div_cancel₀ _ hy]; ring
  have ea : harmonicAffine u = harmonicAffine (l u) * harmonicAffine s := by
    exact (congrArg harmonicAffine e.symm).trans (harmonic_affine_product hs hu)
  have eg : 1+u.im = y*(1+(l u).im) := by
    have h1 := congrArg Complex.im e
    simp only [add_im,mul_im,ofReal_re,ofReal_im,zero_mul,zero_add] at h1
    rw [← h1]
    unfold y
    ring
  change harmonicHolOrbit n ρ v u = _ • ρ (harmonicAffine s)⁻¹ (harmonicHolOrbit n ρ v (l u))
  unfold harmonicHolOrbit
  rw [ea,mul_inv_rev,rep,map_smul,smul_smul,eg,Real.sqrt_mul hs.le,ofReal_mul,mul_pow,mul_inv]

end

attribute [local instance] finiteGroupMeas finiteGroupBorel finiteGroupTop
  finiteGroupHausdorff finiteGroupCompact finiteGroupCountable finitePGLHaar_isHaar
  diagonal_discrete diagonal_countable trace_product_haar trace_product_right

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
    (ν : InfinitePlace F → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)
local notation "R" => traceRight (finitePGLHaar F) ν

theorem harmonic_kl_weight (W : Submodule ℂ H) (n : InfinitePlace F → ℕ)
    (ev : ∀ j, Even (n j+1))
    (identify : ∀ z : H, (∀ j : InfinitePlace F,
      (∀ θ : ℝ, R (1,Pi.mulSingle j (realClass (klRotation θ))) z =
        exp (θ*I)^(n j+1) • z) ∧
      DifferentiableOn ℂ (harmonicHolOrbit (n j) (fun g => R (1,Pi.mulSingle j g)) z)
        {s | 0 < 1+s.im}) → z ∈ W) :
    KLOperatorLaw ν W n ev := by
  by_cases h : ∀ j, Integrable (realTestPGL (n j) (ev j)) (ν j)
  · apply harmonic_kl_local ν W n ev
    intro z hz
    apply identify
    intro j
    obtain ⟨w,rfl⟩ := hz j
    let e := fun g : RealPGL => ((1,Pi.mulSingle j g) : TraceGroup F)
    let ρ := fun g => R (e g)
    have rep (g b : RealPGL) (x : H) : ρ (g*b) x = ρ g (ρ b x) := by
      have he : e (g*b) = e g * e b := by
        apply Prod.ext
        · exact (one_mul _).symm
        funext k
        change Pi.mulSingle (f:=fun _ : InfinitePlace F => RealPGL) j (g*b) k =
          (Pi.mulSingle (f:=fun _ : InfinitePlace F => RealPGL) j g *
            Pi.mulSingle (f:=fun _ : InfinitePlace F => RealPGL) j b) k
        by_cases hk : k = j
        · subst k
          rw [Pi.mul_apply,Pi.mulSingle_eq_same,Pi.mulSingle_eq_same,Pi.mulSingle_eq_same]
        simp only [Pi.mul_apply,Pi.mulSingle_eq_of_ne hk,one_mul]
      unfold ρ
      rw [he,traceRight_mul]
    have hc : Continuous e := by
      apply continuous_const.prodMk
      apply continuous_pi
      intro k
      by_cases hk : k = j
      · subst k
        simp only [Pi.mulSingle_eq_same]
        exact continuous_id
      simp only [Pi.mulSingle_eq_of_ne hk]
      exact continuous_const
    exact ⟨harmonic_image_rotation (ν j) (n j) (ev j) ρ rep w,
      harmonic_affine_holomorphic (n j) ρ rep _ (harmonic_image_lowest (ν j) (n j) (ev j) ρ rep w
        (fun x => (traceRight_continuous _ ν x).comp hc) (h j))⟩
  intro _ _ _ _ _ _ _ hh
  exact (h hh).elim

end QuadraticTwists.Hilbert.Hecke
