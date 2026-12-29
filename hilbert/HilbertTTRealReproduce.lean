import HilbertTTRealPacket
import HilbertTTRealIntegrable
import HilbertIsometricIntegral

/-! §24, v1 lines 5436–5438. A reproducing formula for the real
lowest vector with the normalization of Knightly–Li (16). We use
only the equal-vector integral in LowestInput, multiplicity one
of the lowest rotation character and cyclicity. The two disk
components of the smooth model give absolute convergence. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate InnerProductSpace ENNReal
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {μ : Measure RealPGL} {n : ℕ} {ρ : RealPGL → X ≃ₗᵢ[ℂ] X} {v : X}
    (H : LowestInput μ n ρ v)

def ttRealAnalysis (n : ℕ) (ρ : RealPGL → X ≃ₗᵢ[ℂ] X) (v z : X) (g : RealPGL) :=
  (realDegree n:ℂ) * ⟪ρ g v,z⟫_ℂ

def ttRealFrame (μ : Measure RealPGL) (n : ℕ) (ρ : RealPGL → X ≃ₗᵢ[ℂ] X) (v z : X) :=
  ∫ g, ttRealAnalysis n ρ v z g • ρ g v ∂μ

local notation "F" => ttRealAnalysis n ρ v
local notation "R" => ttRealFrame μ n ρ v
include H

omit [CompleteSpace X] in
theorem tt_analysis_cont (z : X) : Continuous (F z) :=
  continuous_const.mul ((H.cont v).inner continuous_const)

omit [CompleteSpace X] in
theorem tt_analysis_lowest : F v = realTestPGL n H.even := by
  funext g
  rw [ttRealAnalysis,lowest_projector H,lowestCoeff,inner_conj_symm]

omit [CompleteSpace X] in
theorem tt_analysis_shift (z : X) (x g : RealPGL) :
    F (ρ x z) (x*g) = F z g := by
  rw [ttRealAnalysis,H.rep,LinearIsometryEquiv.inner_map_map,ttRealAnalysis]

theorem tt_frame_shift (z : X) (x : RealPGL) :
    R (ρ x z) = ρ x (R z) := by
  letI := H.haar
  unfold ttRealFrame
  rw [← integral_mul_left_eq_self (μ:=μ) (fun g => F (ρ x z) g • ρ g v) x]
  have he : ρ x (R z) = ∫ g, ρ x (F z g • ρ g v) ∂μ :=
    ((ρ x).toLinearIsometry.integral_comp_comm (μ:=μ) (fun g => F z g • ρ g v)).symm
  refine Eq.trans ?_ he.symm
  simp only [tt_analysis_shift H,H.rep,map_smul]

theorem tt_frame_adjoint (z w : X) (hz : Integrable (F z) μ) (hw : Integrable (F w) μ) :
    ⟪w,R z⟫_ℂ = ⟪R w,z⟫_ℂ := by
  rw [← inner_conj_symm (R w) z]
  unfold ttRealFrame
  rw [← integral_inner (orbit_smul_integrable ρ H.cont (tt_analysis_cont H z) hz v),
    ← integral_inner (orbit_smul_integrable ρ H.cont (tt_analysis_cont H w) hw v),
    ← integral_conj]
  apply integral_congr_ae
  filter_upwards with g
  simp only [inner_smul_right,ttRealAnalysis,map_mul,Complex.conj_ofReal,inner_conj_symm]
  ring

variable (line : ∀ w : X, (∀ θ : ℝ, ρ (realClass (klRotation θ)) w =
    Complex.exp (θ*Complex.I)^(n+1) • w) → ∃ a : ℂ, w = a • v)

include line in
theorem tt_frame_lowest : R v = v := by
  letI := H.haar
  have hk (θ : ℝ) : ρ (realClass (klRotation θ)) (R v) =
      Complex.exp (θ*Complex.I)^(n+1) • R v := by
    rw [← tt_frame_shift H,lowest_rotation_vector H θ]
    simp only [ttRealFrame,ttRealAnalysis,inner_smul_right]
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards with g
    rw [mul_left_comm,mul_smul]
  obtain ⟨a,ha⟩ := line _ hk
  have h : ⟪v,R v⟫_ℂ = 1 := by
    rw [ttRealFrame,tt_analysis_lowest H,
      ← integral_inner (orbit_smul_integrable ρ H.cont (realTest_cont _ _)
        (tt_real_projector_integrable μ H.weight H.even) v)]
    simp only [inner_smul_right]
    exact (lowest_integral H).2
  rw [ha,inner_smul_right,inner_self_eq_norm_sq_to_K,H.unit] at h
  simp at h
  rw [ha,h,one_smul]

variable (total : ∀ y : X, (∀ x : RealPGL, ⟪ρ x v,y⟫_ℂ = 0) → y = 0)

include line total in
theorem tt_frame_reproduce (z : X) (hz : Integrable (F z) μ) :
    z = ∫ g, F z g • ρ g v ∂μ := by
  letI := H.haar
  change z = R z
  apply sub_eq_zero.mp
  apply total
  intro x
  have hi : Integrable (F (ρ x v)) μ := by
    have hf : F (ρ x v) = (realTestPGL n H.even) ∘ (fun g => x⁻¹*g) := by
      funext g
      rw [Function.comp_apply,← tt_analysis_lowest H,← tt_analysis_shift H v x, mul_inv_cancel_left]
    rw [hf]
    have hi := tt_real_projector_integrable μ H.weight H.even
    exact ((measurePreserving_mul_left μ x⁻¹).integrable_comp hi.aestronglyMeasurable).mpr hi
  rw [inner_sub_right,tt_frame_adjoint H z (ρ x v) hz hi,tt_frame_shift H,
      tt_frame_lowest H line,sub_self]


omit H in
theorem tt_disk_point (g : RealMatˣ) (hg : 0 < g.val.det) :
    realDen (realFlip*g).val / realDen g.val ∈ Metric.closedBall (0:ℂ) 1 := by
  rw [Metric.mem_closedBall,dist_zero_right,norm_div,div_le_iff₀
    ((den_compare hg).1.trans_le (den_compare hg).2.1),one_mul]
  have he : frobSq (realFlip * g).val = frobSq g.val := by
    change frobSq (!![(-1:ℝ),0;0,1] * g.val) = _
    simp [frobSq,Matrix.mul_apply,Fin.sum_univ_two]
  have hs := realDen_sq (realFlip * g).val
  rw [flip_det,he] at hs
  nlinarith [realDen_sq g.val,norm_nonneg (realDen g.val)]

/-- The coordinate is the negative conjugate Cayley coordinate of g.i.
The two functions describe the two determinant components, with
the negative component viewed after the fixed reflection. Only
continuous extension to the closed disk is needed. -/
def TTRealDiskVector (ρ : RealPGL → X ≃ₗᵢ[ℂ] X) (v z : X) : Prop :=
  ∃ f : Bool → ℂ → ℂ, (∀ b, ContinuousOn (f b) (Metric.closedBall 0 1)) ∧
    ∀ b : Bool, ∀ g : RealMatˣ, 0 < g.val.det →
      ⟪ρ (realClass (if b then realFlip*g else g)) v,z⟫_ℂ =
      ⟪ρ (realClass g) v,v⟫_ℂ * f b (realDen (realFlip*g).val / realDen g.val)

omit [CompleteSpace X] in
theorem tt_disk_decay (z : X) (hz : TTRealDiskVector ρ v z) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖F z x‖ ≤ B * (realHeight x)⁻¹^(n+1) := by
  obtain ⟨f,hc,hf⟩ := hz
  choose C hC using fun b => (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn (hc b)
  let D := max 0 (max (C false) (C true))
  have hd : 0 ≤ D := le_max_left _ _
  have hp := realDegree_pos H.weight
  refine ⟨D * (realDegree n * 2^(n+1)),by positivity,?_⟩
  intro x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  change ‖F z (realClass g)‖ ≤ D * (realDegree n * 2^(n+1)) * (realHeight (realClass g))⁻¹ ^ (n+1)
  obtain ⟨b,a,ha,he⟩ : ∃ (b : Bool) (a : RealMatˣ), 0 < a.val.det ∧
      g = (if b then realFlip*a else a) := by
    rcases lt_or_gt_of_ne (real_det_ne g) with h | h
    · refine ⟨true,realFlip*g,by rw [flip_det]; linarith,?_⟩
      have hh : realFlip * realFlip = 1 := by
        apply Units.ext
        change !![(-1:ℝ),0;0,1] * !![(-1:ℝ),0;0,1] = (1 : RealMat)
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
      simp [← mul_assoc,hh]
    exact ⟨false,g,h,rfl⟩
  have hh : realHeight (realClass g) = realHeight (realClass a) := by
    rw [he,height_lift,height_lift]
    split
    · exact flip_height a
    rfl
  have hb : C b ≤ D := by
    apply le_trans _ (le_max_right _ _)
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  rw [hh,he,ttRealAnalysis,hf b a ha,← mul_assoc]
  change ‖F v (realClass a) * _‖ ≤ _
  rw [tt_analysis_lowest H,norm_mul,mul_comm,mul_assoc D]
  exact mul_le_mul ((hC b _ (tt_disk_point a ha)).trans hb)
    (real_decay_upper n H.even _) (norm_nonneg _) hd

include line total in
theorem tt_disk_synthesis (z : X) (hz : TTRealDiskVector ρ v z) :
    ∃ f : RealPGL → ℂ, Continuous f ∧ Integrable f μ ∧ z = ∫ g, f g • ρ g v ∂μ := by
  letI := H.haar
  obtain ⟨B,hb,hf⟩ := tt_disk_decay H z hz
  obtain ⟨C,hc,hs⟩ := tt_real_shell_bound μ
  have hi := tt_projector_of_shell μ hc hs tt_real_height_sq H.weight _ hb
    (tt_analysis_cont H z) hf
  exact ⟨_,tt_analysis_cont H z,hi,tt_frame_reproduce H line total z hi⟩

end QuadraticTwists.Hilbert.Hecke
