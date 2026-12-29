import HilbertRealTopology
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Instances.Matrix

/-! §24, lines 5474–5487. A linear Haar volume bound in squared
Frobenius height for PGL(2,R), for the real projector integrability
step following Knightly–Li (16). Round the projection of one row on
the larger row. A row exchange and O(M) triangular left translates
suffice for a shell of squared height M. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Topology Finset
open scoped Classical ENNReal
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
set_option maxHeartbeats 1400000

theorem tt_real_height_formula (g : RealMatˣ) :
    realHeight (realClass g)^2 = frobSq g.val / |g.val.det| := by
  rw [height_lift,matHeight,div_pow,Real.sq_sqrt (by unfold frobSq; positivity),
    Real.sq_sqrt (abs_nonneg _)]

theorem tt_real_height_sq (x : RealPGL) : 2 ≤ realHeight x ^ 2 := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  change 2 ≤ realHeight (realClass g) ^ 2
  rw [tt_real_height_formula,le_div_iff₀ (abs_pos.mpr (real_det_ne g))]
  exact frob_det _

def ttRealBox : Set RealMat :=
  (Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-3:ℝ) 3) ∩
    {g : RealMat | |g.det| = 1}

theorem tt_real_box_compact : IsCompact ttRealBox := by
  have h : IsCompact (Set.univ.pi fun _ : Fin 2 =>
      Set.univ.pi fun _ : Fin 2 => Set.Icc (-3:ℝ) 3) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hd : Continuous (fun g : RealMat => |g.det|) := continuous_id.matrix_det.abs
  exact h.inter_right (isClosed_eq hd continuous_const)

def ttRealLift (g : ttRealBox) : RealMatˣ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero g.val (by
    have h : |g.val.det| = 1 := g.property.2
    exact abs_ne_zero.mp (h.trans_ne one_ne_zero))

theorem tt_real_lift_cont : Continuous ttRealLift := by
  refine Units.continuous_iff.mpr ⟨continuous_subtype_val,?_⟩
  simp only [Matrix.coe_units_inv]
  apply continuous_iff_continuousAt.mpr
  intro g
  have hi : ContinuousAt Ring.inverse (ttRealLift g).val.det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (real_det_ne _)
  exact (continuousAt_matrix_inv _ hi).comp (f:=fun y : ttRealBox => (ttRealLift y).val)
    (show ContinuousAt (fun y : ttRealBox => (ttRealLift y).val) g from continuous_subtype_val.continuousAt)

def ttRealCore := (realClass ∘ ttRealLift) '' Set.univ

theorem tt_real_core_compact : IsCompact ttRealCore := by
  letI := isCompact_iff_compactSpace.mp tt_real_box_compact
  have hc : Continuous realClass := continuous_quot_mk
  exact isCompact_univ.image (hc.comp tt_real_lift_cont)

theorem tt_real_core_mem (g : RealMatˣ) (h : realHeight (realClass g)^2 ≤ 6) :
    realClass g ∈ ttRealCore := by
  let a := (Real.sqrt |g.val.det|)⁻¹
  have hd := abs_pos.mpr (real_det_ne g)
  have ha : a ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hd).ne'
  have hs : a^2 = |g.val.det|⁻¹ := by rw [show a = _ from rfl,inv_pow,Real.sq_sqrt hd.le]
  let G := a • g.val
  have hdG : |G.det| = 1 := by
    rw [show G = a • g.val from rfl,Matrix.det_smul,Fintype.card_fin,abs_mul,
      abs_of_nonneg (sq_nonneg _),hs,inv_mul_cancel₀ hd.ne']
  have hf : frobSq G ≤ 6 := by
    have he : frobSq G = a^2 * frobSq g.val := by
      simp only [G,frobSq,Matrix.smul_apply,smul_eq_mul]
      ring
    rw [he,hs,mul_comm,← div_eq_mul_inv,← tt_real_height_formula]
    exact h
  have hg : G ∈ ttRealBox := by
    refine ⟨?_,hdG⟩
    intro i _ j _
    apply Set.mem_Icc.mpr
    unfold frobSq at hf
    fin_cases i <;> fin_cases j <;> dsimp <;> constructor <;>
      nlinarith [sq_nonneg (G 0 0),sq_nonneg (G 0 1),sq_nonneg (G 1 0),sq_nonneg (G 1 1)]
  refine ⟨⟨G,hg⟩,Set.mem_univ _,?_⟩
  symm
  apply (QuotientGroup.eq (s:=realScalars) (a:=g) (b:=ttRealLift ⟨G,hg⟩)).mpr
  refine ⟨Units.mk0 a ha,?_⟩
  rw [Units.val_mul]
  change (g⁻¹).val * (a • g.val) = a • (1 : RealMat)
  rw [Matrix.mul_smul,Units.inv_mul]


def ttRealShear (M : ℕ) (hM : 0 < M) (r : ℤ) : RealMatˣ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(1:ℝ),0;-(r:ℝ),M]
    (by simp [Matrix.det_fin_two,hM.ne'])

def ttRealExchange : RealMatˣ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(0:ℝ),1;1,0] (by norm_num [Matrix.det_fin_two])

def ttRowSize (g : RealMat) (i : Fin 2) := g i 0 ^ 2 + g i 1 ^ 2

theorem tt_real_exchange (g : RealMatˣ) :
    ttRowSize (ttRealExchange * g).val 0 = ttRowSize g.val 1 ∧
    ttRowSize (ttRealExchange * g).val 1 = ttRowSize g.val 0 ∧
    realHeight (realClass (ttRealExchange * g))^2 = realHeight (realClass g)^2 := by
  rw [tt_real_height_formula,tt_real_height_formula,Units.val_mul,Matrix.det_mul]
  rw [show ttRealExchange.val = !![(0:ℝ),1;1,0] from rfl]
  rw [show (!![(0:ℝ),1;1,0]).det = -1 by norm_num [Matrix.det_fin_two],neg_one_mul,abs_neg]
  simp [ttRowSize,Matrix.mul_apply,Fin.sum_univ_two,frobSq]
  ring

theorem tt_real_round {A B P D : ℝ} (hA : 0 < A) (hB : B ≤ A)
    (hid : P^2 + D^2 = A*B) (M : ℕ) (hM : 0 < M)
    (hl : M*D ≤ A+B) (hu : A+B ≤ 2*M*D) :
    ∃ r ∈ Icc (-(M:ℤ)) (M:ℤ),
      A^2 + (M*P-(r:ℝ)*A)^2 + (M*D)^2 ≤ 6*(M*D)*A := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hp : P^2 ≤ A^2 := by nlinarith [mul_le_mul_of_nonneg_left hB hA.le,sq_nonneg D]
  have hpl : -A ≤ P := by nlinarith
  have hpu : P ≤ A := by nlinarith
  let r : ℤ := ⌊(M:ℝ)*P/A⌋
  have hr : (r:ℝ) ≤ M*P/A := Int.floor_le _
  have hs : M*P/A < (r:ℝ)+1 := Int.lt_floor_add_one _
  have lo : -(M:ℤ) ≤ r := by
    apply Int.le_floor.mpr
    rw [Int.cast_neg,Int.cast_natCast,le_div_iff₀ hA,neg_mul,← mul_neg]
    exact mul_le_mul_of_nonneg_left hpl hm.le
  have hi : (r:ℝ) ≤ M := hr.trans ((div_le_iff₀ hA).mpr
    (mul_le_mul_of_nonneg_left hpu hm.le))
  refine ⟨r,mem_Icc.mpr ⟨lo,by exact_mod_cast hi⟩,?_⟩
  have h0 := sub_nonneg.mpr ((le_div_iff₀ hA).mp hr)
  have h1 : M*P-(r:ℝ)*A ≤ A := by linarith [(div_lt_iff₀ hA).mp hs]
  have hb : 0 ≤ B := nonneg_of_mul_nonneg_right (by rw [← hid]; positivity) hA
  have h2 : A ≤ 2*(M*D) := by linarith
  have h3 : M*D ≤ 2*A := by linarith
  have h4 : 0 ≤ (M:ℝ)*D := by linarith
  nlinarith only [pow_le_pow_left₀ h0 h1 2, mul_le_mul_of_nonneg_right h2 hA.le,
    mul_le_mul_of_nonneg_left h3 h4]

theorem tt_real_dominant (g : RealMatˣ) (M : ℕ) (hM : 0 < M)
    (hm : (M:ℝ) ≤ realHeight (realClass g)^2)
    (hm' : realHeight (realClass g)^2 ≤ 2*M)
    (hr : ttRowSize g.val 1 ≤ ttRowSize g.val 0) :
    ∃ r ∈ Icc (-(M:ℤ)) (M:ℤ), realClass (ttRealShear M hM r * g) ∈ ttRealCore := by
  let A := ttRowSize g.val 0
  let B := ttRowSize g.val 1
  let D := |g.val.det|
  let P := g.val 0 0*g.val 1 0 + g.val 0 1*g.val 1 1
  have hd : 0 < D := abs_pos.mpr (real_det_ne g)
  have hf : frobSq g.val = A+B := by unfold A B ttRowSize frobSq; ring
  rw [tt_real_height_formula,hf,le_div_iff₀ hd] at hm
  rw [tt_real_height_formula,hf,div_le_iff₀ hd] at hm'
  have ha : 0 < A := by
    have hD := frob_det g.val
    rw [hf] at hD
    change B ≤ A at hr
    change 2*D ≤ A+B at hD
    linarith
  have hid : P^2 + D^2 = A*B := by
    unfold P D A B ttRowSize
    rw [sq_abs,Matrix.det_fin_two]
    ring
  obtain ⟨r,hri,he⟩ := tt_real_round ha hr hid M hM hm hm'
  refine ⟨r,hri,tt_real_core_mem _ ?_⟩
  rw [tt_real_height_formula,div_le_iff₀ (abs_pos.mpr (real_det_ne _)),Units.val_mul,
    Matrix.det_mul,abs_mul]
  have es : (ttRealShear M hM r).val = !![(1:ℝ),0;-(r:ℝ),M] := rfl
  rw [es,show |(!![(1:ℝ),0;-(r:ℝ),M]).det| = (M:ℝ) by
    simp [Matrix.det_fin_two,abs_of_nonneg]]
  apply le_of_mul_le_mul_right _ ha
  refine le_trans (le_of_eq ?_) he
  unfold A P D ttRowSize frobSq
  rw [mul_pow (M:ℝ) |g.val.det|, sq_abs,Matrix.det_fin_two]
  simp [Matrix.mul_apply,Fin.sum_univ_two]
  ring


def ttRealPiece (M : ℕ) (hM : 0 < M) (r : ℤ) : Set RealPGL :=
  ((realClass (ttRealShear M hM r) * ·) ⁻¹' ttRealCore) ∪
    ((realClass (ttRealShear M hM r * ttRealExchange) * ·) ⁻¹' ttRealCore)

theorem tt_real_shell_cover (M : ℕ) (hM : 0 < M) :
    {x : RealPGL | (M:ℝ) ≤ realHeight x ^ 2 ∧ realHeight x ^ 2 ≤ 2*(M:ℝ)} ⊆
      ⋃ r ∈ Icc (-(M:ℤ)) (M:ℤ), ttRealPiece M hM r := by
  intro x h
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  change (M:ℝ) ≤ realHeight (realClass g)^2 ∧ realHeight (realClass g)^2 ≤ 2*M at h
  rcases le_total (ttRowSize g.val 1) (ttRowSize g.val 0) with hr | hr
  · obtain ⟨r,hri,hg⟩ := tt_real_dominant g M hM h.1 h.2 hr
    rw [map_mul] at hg
    exact Set.mem_iUnion₂.mpr ⟨r,hri,Or.inl hg⟩
  obtain ⟨ha,hb,he⟩ := tt_real_exchange g
  rw [← he] at h
  obtain ⟨r,hri,hg⟩ := tt_real_dominant (ttRealExchange*g) M hM h.1 h.2 (by rwa [ha,hb])
  rw [← mul_assoc,map_mul] at hg
  exact Set.mem_iUnion₂.mpr ⟨r,hri,Or.inr hg⟩

theorem tt_real_shell_bound (μ : Measure RealPGL) [μ.IsHaarMeasure] :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ M : ℕ, 0 < M →
      μ {x : RealPGL | (M:ℝ) ≤ realHeight x ^ 2 ∧ realHeight x ^ 2 ≤ 2*(M:ℝ)} ≤ C * M := by
  let c := μ ttRealCore
  have hc : c ≠ ∞ := tt_real_core_compact.measure_ne_top
  refine ⟨(c+c)*3,ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hc,hc⟩) (by norm_num),?_⟩
  intro M hM
  let T := Icc (-(M:ℤ)) (M:ℤ)
  have ht : T.card ≤ 3*M := by
    unfold T
    rw [Int.card_Icc]
    omega
  have hh (r : ℤ) : μ (ttRealPiece M hM r) ≤ c+c := by
    refine (measure_union_le _ _).trans ?_
    rw [measure_preimage_mul,measure_preimage_mul]
  refine (measure_mono (tt_real_shell_cover M hM)).trans
    ((measure_biUnion_finset_le (μ:=μ) T (ttRealPiece M hM)).trans ?_)
  refine (sum_le_sum (fun r (_ : r ∈ T) => hh r)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_comm _ (c+c),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (zero_le _)
  exact_mod_cast ht

end QuadraticTwists.Hilbert.Hecke

