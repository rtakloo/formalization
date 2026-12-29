import HilbertTTRealReproduce
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.NormedSpace.FunctionSeries
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.PSeries

/-! §24, v1 lines 5436–5438. Rotation derivatives and the two disk
components of the discrete series. The basis data below concern
individual normalized monomials only. We recover boundary values of
arbitrary smooth vectors with a uniform summable bound on both disks. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Complex Filter Topology
open scoped Classical ComplexConjugate InnerProductSpace ContDiff
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {μ : Measure RealPGL} {n : ℕ} {ρ : RealPGL → X ≃ₗᵢ[ℂ] X} {v : X}

def ttDiskRate (n : ℕ) (b : Bool) (j : ℕ) : ℂ :=
  if b then -((n+1+2*j:ℕ):ℂ)*I else ((n+1+2*j:ℕ):ℂ)*I

def ttDiskFactor (n j : ℕ) : ℂ := (Real.sqrt ((n+j).choose n : ℝ) : ℂ)

def ttDiskOrbit (ρ : RealPGL → X ≃ₗᵢ[ℂ] X) (z : X) (θ : ℝ) :=
  ρ (realClass (klRotation θ)) z

theorem tt_disk_deriv (u : X) (f : ℝ → X) (s a : ℂ)
    (h : ∀ t : ℝ, ⟪u,f t⟫_ℂ = exp (t*s) * a)
    (hf : ContDiff ℝ ∞ f) (k : ℕ) (t : ℝ) :
    ⟪u,iteratedDeriv k f t⟫_ℂ = s^k * exp (t*s) * a := by
  induction k generalizing t with
  | zero => simp [h]
  | succ k ih =>
    have hd := ((contDiff_infty.mp hf (k+1)).differentiable_iteratedDeriv k (by exact_mod_cast Nat.lt_succ_self k) t).hasDerivAt
    have hu := HasDerivAt.inner ℂ (hasDerivAt_const t u) hd
    have he : (fun x : ℝ => ⟪u,iteratedDeriv k f x⟫_ℂ) =
        (fun x : ℝ => s^k * exp (x*s) * a) := funext ih
    simp only [he,inner_zero_left,add_zero] at hu
    have hb := (((((hasDerivAt_id' t).ofReal_comp).mul_const s).cexp).const_mul (s^k)).mul_const a
    rw [iteratedDeriv_succ]
    exact (hu.unique hb).trans (by push_cast; ring)

theorem tt_disk_rotate_coeff (u z : X) (s : ℂ)
    (hw : ∀ θ : ℝ, ttDiskOrbit ρ u θ = exp (θ*s) • u) (t : ℝ) :
    ⟪u,ttDiskOrbit ρ z t⟫_ℂ = exp (t*s) * ⟪u,z⟫_ℂ := by
  have he : ⟪ttDiskOrbit ρ u t,ttDiskOrbit ρ z t⟫_ℂ = ⟪u,z⟫_ℂ :=
    (ρ _).inner_map_map _ _
  by_cases hz : u = 0
  · simp [hz]
  have hn : ‖exp (t*s)‖ = 1 := by
    have hf := congrArg norm (hw t)
    unfold ttDiskOrbit at hf
    rw [LinearIsometryEquiv.norm_map,norm_smul] at hf
    exact (mul_right_cancel₀ (norm_ne_zero_iff.mpr hz) (hf.symm.trans (one_mul _).symm))
  rw [hw,inner_smul_left] at he
  rw [← he,← mul_assoc,mul_conj,Complex.normSq_eq_norm_sq,hn]
  simp

theorem tt_disk_factor_bound (n j : ℕ) :
    ‖ttDiskFactor n j‖ ≤ ((n+1+2*j:ℕ):ℝ)^n := by
  rw [ttDiskFactor,norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  have h : ((n+j).choose n:ℝ) ≤ ((n+1+2*j:ℕ):ℝ)^n := by
    exact_mod_cast (Nat.choose_le_pow (n+j) n).trans
      (Nat.pow_le_pow_left (show n+j ≤ n+1+2*j by omega) n)
  have h1 : 1 ≤ ((n+1+2*j:ℕ):ℝ)^n := one_le_pow₀ (by exact_mod_cast (show 1 ≤ n+1+2*j by omega))
  exact (Real.sqrt_le_iff.mpr ⟨by positivity,h.trans (by nlinarith)⟩)

variable (B : HilbertBasis (Bool × ℕ) ℂ X)
    (rot : ∀ b j θ, ttDiskOrbit ρ (B (b,j)) θ = exp (θ*ttDiskRate n b j) • B (b,j))

include rot in
theorem tt_disk_term_bound (z : X) (hz : ContDiff ℝ ∞ (ttDiskOrbit ρ z))
    (b : Bool) (j : ℕ) (x : ℂ) (hx : x ∈ Metric.closedBall (0:ℂ) 1) :
    ‖ttDiskFactor n j * x^j * ⟪B (b,j),z⟫_ℂ‖ ≤
      ‖iteratedDeriv (n+2) (ttDiskOrbit ρ z) 0‖ * (1 / ((j+1:ℕ):ℝ)^2) := by
  let m : ℝ := ↑(n+1+2*j:ℕ)
  have hm : 0 < m := by unfold m; positivity
  have hj : ((j+1:ℕ):ℝ) ≤ m := by unfold m; exact_mod_cast (show j+1 ≤ n+1+2*j by omega)
  have hr : ‖ttDiskRate n b j‖ = m := by cases b <;> simp only [ttDiskRate,m,Bool.false_eq_true,if_false,if_true,norm_mul,norm_neg,norm_natCast,norm_I,mul_one]
  have he := tt_disk_deriv (B (b,j)) _ _ _
    (tt_disk_rotate_coeff _ z _ (rot b j)) hz (n+2) 0
  have hu := norm_inner_le_norm (𝕜:=ℂ) (B (b,j)) (iteratedDeriv (n+2) (ttDiskOrbit ρ z) 0)
  rw [he,B.orthonormal.1,one_mul] at hu
  simp only [ofReal_zero,zero_mul,exp_zero,mul_one,norm_mul,norm_pow,hr] at hu
  rw [Metric.mem_closedBall,dist_zero_right] at hx
  rw [norm_mul,norm_mul,norm_pow,mul_one_div,le_div_iff₀ (by positivity)]
  have ha : ‖ttDiskFactor n j‖ * ‖x‖^j ≤ m^n :=
    (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans
      (tt_disk_factor_bound n j)
  refine le_trans ?_ hu
  rw [pow_add,mul_right_comm (m^n)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
    (pow_le_pow_left₀ (by positivity) hj _) (by positivity) (by positivity)

variable (mono : ∀ (b : Bool) (g : RealMatˣ), 0 < g.val.det → ∀ (c : Bool) (j : ℕ),
    ⟪ρ (realClass (if b then realFlip*g else g)) v,B (c,j)⟫_ℂ =
      if b = c then ⟪ρ (realClass g) v,v⟫_ℂ *
        (ttDiskFactor n j * (realDen (realFlip*g).val / realDen g.val)^j) else 0)

include rot mono in
theorem tt_smooth_disk (z : X) (hz : ContDiff ℝ ∞ (ttDiskOrbit ρ z)) :
    TTRealDiskVector ρ v z := by
  let f := fun (b : Bool) (j : ℕ) (x : ℂ) =>
    ttDiskFactor n j * x^j * ⟪B (b,j),z⟫_ℂ
  refine ⟨fun b x => ∑' j, f b j x,?_,?_⟩
  · intro b
    have hs := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    exact continuousOn_tsum (f:=f b) (fun j => by unfold f; fun_prop)
      (hs.mul_left _) (tt_disk_term_bound B rot z hz b)
  intro b g hg
  let y := ρ (realClass (if b then realFlip*g else g)) v
  let t := fun i : Bool × ℕ => ⟪y,B i⟫_ℂ * ⟪B i,z⟫_ℂ
  have ht : HasSum t ⟪y,z⟫_ℂ := B.hasSum_inner_mul_inner y z
  rw [← ht.tsum_eq,ht.summable.tsum_prod,tsum_eq_single b]
  · rw [← tsum_mul_left]
    apply tsum_congr
    intro j
    unfold t f y
    rw [mono b g hg b j,if_pos rfl,mul_assoc]
  · intro c hc
    simp [t,y,mono b g hg,hc.symm]

theorem tt_disk_rate_injective (n : ℕ) :
    Function.Injective (fun i : Bool × ℕ => ttDiskRate n i.1 i.2) := by
  rintro ⟨b,j⟩ ⟨c,k⟩ h
  cases b <;> cases c <;>
    simp only [ttDiskRate,Bool.false_eq_true,if_false,if_true,mul_left_inj' I_ne_zero,
      neg_inj,Nat.cast_inj,Prod.mk.injEq] at h ⊢
  · exact ⟨trivial,by omega⟩
  · have e := congrArg Complex.re h
    simp only [neg_re,natCast_re] at e
    exfalso
    linarith [show (0:ℝ) < ↑(n+1+2*j:ℕ) by positivity,
      show (0:ℝ) < ↑(n+1+2*k:ℕ) by positivity]
  · have e := congrArg Complex.re h
    simp only [neg_re,natCast_re] at e
    exfalso
    linarith [show (0:ℝ) < ↑(n+1+2*j:ℕ) by positivity,
      show (0:ℝ) < ↑(n+1+2*k:ℕ) by positivity]
  · exact ⟨trivial,by omega⟩

include rot in
theorem tt_disk_simple (i : Bool × ℕ) (z : X)
    (hz : ∀ θ : ℝ, ttDiskOrbit ρ z θ = exp (θ * ttDiskRate n i.1 i.2) • z) :
    ∃ a : ℂ, z = a • B i := by
  have ht := B.hasSum_repr z
  refine ⟨B.repr z i,ht.tsum_eq.symm.trans (tsum_eq_single i ?_)⟩
  rintro ⟨b,j⟩ h
  have he : (fun θ : ℝ => exp (θ * ttDiskRate n i.1 i.2) * ⟪B (b,j),z⟫_ℂ) =
      fun θ : ℝ => exp (θ * ttDiskRate n b j) * ⟪B (b,j),z⟫_ℂ := by
    funext θ
    rw [← tt_disk_rotate_coeff _ z _ (rot b j),hz,inner_smul_right]
  have hd (s : ℂ) := ((((hasDerivAt_id' (0:ℝ)).ofReal_comp).mul_const s).cexp).mul_const
    ⟪B (b,j),z⟫_ℂ
  have ha := hd (ttDiskRate n i.1 i.2)
  rw [he] at ha
  have hb := ha.unique (hd (ttDiskRate n b j))
  simp only [ofReal_zero,zero_mul,exp_zero,ofReal_one,one_mul] at hb
  rw [B.repr_apply_apply,show ⟪B (b,j),z⟫_ℂ = 0 from
    by_contra fun hn => h (tt_disk_rate_injective n (mul_right_cancel₀ hn hb).symm),zero_smul]

variable (H : LowestInput μ n ρ v)
include H

include rot in
theorem tt_disk_lowest (z : X) (hz : ∀ θ : ℝ,
    ρ (realClass (klRotation θ)) z = exp (θ*I)^(n+1) • z) :
    ∃ a : ℂ, z = a • v := by
  have he (θ : ℝ) : exp (θ*I)^(n+1) = exp (θ*ttDiskRate n false 0) := by
    rw [← Complex.exp_nat_mul]
    simp only [ttDiskRate,Bool.false_eq_true,if_false,mul_zero,add_zero]
    congr 1
    ring
  obtain ⟨a,ha⟩ := tt_disk_simple B rot (false,0) z (fun θ => by
    rw [ttDiskOrbit,hz,he])
  obtain ⟨c,hc⟩ := tt_disk_simple B rot (false,0) v (fun θ => by
    rw [ttDiskOrbit,lowest_rotation_vector H,he])
  have hn : c ≠ 0 := by
    intro h
    have h₁ := H.unit
    rw [hc,h,zero_smul,norm_zero] at h₁
    exact zero_ne_one h₁
  exact ⟨a/c,by rw [ha,hc,smul_smul,div_mul_cancel₀ _ hn]⟩

include mono in
theorem tt_disk_overlap (i : Bool × ℕ) : ∃ g : RealPGL, ⟪ρ g v,B i⟫_ℂ ≠ 0 := by
  let g : RealMatˣ := detUnit (K:=ℝ) ⟨!![2,0;0,1],by norm_num [Matrix.det_fin_two]⟩
  have hd : g.val.det = 2 := by
    change (!![(2:ℝ),0;0,1]).det = _
    norm_num [Matrix.det_fin_two]
  have hg : 0 < g.val.det := by rw [hd]; norm_num
  have ha : realDen g.val ≠ 0 := norm_pos_iff.mp ((den_compare hg).1.trans_le (den_compare hg).2.1)
  have hb : realDen (realFlip*g).val ≠ 0 := by
    change realDen (!![(-1:ℝ),0;0,1] * !![2,0;0,1]) ≠ 0
    intro e
    have h := congrArg Complex.im e
    norm_num [realDen,Matrix.mul_apply,Fin.sum_univ_two] at h
  have hv : ⟪ρ (realClass g) v,v⟫_ℂ ≠ 0 := by
    rw [← inner_conj_symm _ _,show ⟪v,ρ (realClass g) v⟫_ℂ = lowestCoeff ρ v (realClass g) from rfl,
      H.pos g hg]
    have he : (-(2:ℂ)*I) ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
    exact ((map_ne_zero _).mpr (div_ne_zero (mul_ne_zero (pow_ne_zero _ (ofReal_ne_zero.mpr hg.ne'))
      (pow_ne_zero _ he)) (pow_ne_zero _ ((map_ne_zero _).mpr ha))))
  obtain ⟨b,j⟩ := i
  have hj : ttDiskFactor n j ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by
    exact_mod_cast Nat.choose_pos (show n ≤ n+j by omega))).ne'
  refine ⟨realClass (if b then realFlip*g else g),?_⟩
  rw [mono b g hg b j,if_pos rfl]
  exact mul_ne_zero hv (mul_ne_zero hj (pow_ne_zero _ (div_ne_zero hb ha)))

variable [CompleteSpace X]

include rot mono in
theorem tt_disk_total (y : X) (hy : ∀ g, ⟪ρ g v,y⟫_ℂ = 0) : y = 0 := by
  let W : Submodule ℂ X := {
    carrier := {w | ∀ g, ⟪ρ g v,w⟫_ℂ = 0}
    zero_mem' := fun _ => inner_zero_right _
    add_mem' := fun ha hb g => by rw [inner_add_right,ha g,hb g,add_zero]
    smul_mem' := fun c _ ha g => by rw [inner_smul_right,ha g,mul_zero] }
  have hw : IsClosed (W : Set X) := by
    change IsClosed {w | ∀ g, ⟪ρ g v,w⟫_ℂ = 0}
    rw [Set.setOf_forall]
    exact isClosed_iInter fun _ => isClosed_eq (continuous_const.inner continuous_id) continuous_const
  letI : CompleteSpace W := hw.completeSpace_coe
  have hone (z : X) : ρ 1 z = z := by
    apply (ρ 1).injective
    rw [← H.rep,one_mul]
  have inv (g : RealPGL) (z : X) (hz : z ∈ W) : ρ g z ∈ W := by
    intro x
    have he := (ρ g).inner_map_map (ρ (g⁻¹*x) v) z
    rw [← H.rep,mul_inv_cancel_left] at he
    exact he.trans (hz _)
  let P := W.subtypeL.comp W.orthogonalProjection
  have comm (g : RealPGL) (z : X) : P (ρ g z) = ρ g (P z) := by
    refine Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero
      (inv g _ (W.orthogonalProjection z).property) ?_
    intro w hw'
    have he : ρ g (ρ g⁻¹ w) = w := by rw [← H.rep,mul_inv_cancel,hone]
    rw [← map_sub,← he,(ρ g).inner_map_map]
    exact Submodule.orthogonalProjection_inner_eq_zero z _ (inv g⁻¹ w hw')
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  rw [← (B.hasSum_inner_mul_inner y y).tsum_eq]
  suffices hz : ∀ i, ⟪B i,y⟫_ℂ = 0 by simp [hz]
  intro i
  obtain ⟨g,hg⟩ := tt_disk_overlap B mono H i
  obtain ⟨a,ha⟩ := tt_disk_simple B rot i (P (B i)) (fun θ => by
    rw [ttDiskOrbit,← comm,show ρ (realClass (klRotation θ)) (B i) =
      exp (θ*ttDiskRate n i.1 i.2) • B i from rot i.1 i.2 θ,map_smul])
  have hp : ⟪ρ g v,P (B i)⟫_ℂ = 0 := (W.orthogonalProjection (B i)).property g
  rw [ha,inner_smul_right] at hp
  have ho : ⟪B i - P (B i),y⟫_ℂ = 0 :=
    Submodule.orthogonalProjection_inner_eq_zero _ _ (show y ∈ W from hy)
  rwa [ha,(mul_eq_zero.mp hp).resolve_right hg,zero_smul,sub_zero] at ho

include rot mono in
theorem tt_smooth_synthesis (z : X) (hz : ContDiff ℝ ∞ (ttDiskOrbit ρ z)) :
    ∃ f : RealPGL → ℂ, Continuous f ∧ Integrable f μ ∧ z = ∫ g, f g • ρ g v ∂μ :=
  tt_disk_synthesis H (tt_disk_lowest B rot H) (tt_disk_total B rot mono H) z
    (tt_smooth_disk B rot mono z hz)

end QuadraticTwists.Hilbert.Hecke
