import HilbertHarmonicArchMean

/-! §24, v1 lines 5512–5519. Affine and rotation coordinates for the
real group, with compact densities extended across the chart boundary. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Set Real Filter
open scoped Classical Topology
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
set_option maxHeartbeats 1600000

def harmonicPatch : Set (ℂ × ℝ) :=
  harmonicUpper ×ˢ Ioo (-(π/2)) (π/2)

def harmonicPatchMap (p : ℂ × ℝ) := harmonicPolarPoint p.2 p.1

def harmonicPatchRead (M : RealMat) : ℂ × ℝ :=
  let q := M 1 0 ^ 2 + M 1 1 ^ 2
  (⟨(M 0 0 * M 1 0 + M 0 1 * M 1 1)/q, M.det/q - 1⟩,
    arctan (-(M 1 0) / M 1 1))

theorem harmonic_patch_scale (M : RealMat) (a : ℝˣ) :
    harmonicPatchRead (a.val • M) = harmonicPatchRead M := by
  have h := a.ne_zero
  simp only [harmonicPatchRead,Matrix.smul_apply,smul_eq_mul,Matrix.det_smul,Fintype.card_fin,
    mul_pow,← mul_add,← mul_neg]
  rw [show a.val * M 0 0 * (a.val * M 1 0) + a.val * M 0 1 * (a.val * M 1 1) =
      a.val^2 * (M 0 0 * M 1 0 + M 0 1 * M 1 1) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 h),mul_div_mul_left _ _ (pow_ne_zero 2 h),
    mul_div_mul_left _ _ h]

def harmonicPatchInv := realDescend harmonicPatchRead harmonic_patch_scale

theorem harmonic_patch_left {p : ℂ × ℝ} (h : p ∈ harmonicPatch) :
    harmonicPatchInv (harmonicPatchMap p) = p := by
  rcases p with ⟨s,β⟩
  have hy : 0 < 1+s.im := h.1
  have hb : β ∈ Ioo (-(π/2)) (π/2) := h.2
  let a := Matrix.GeneralLinearGroup.mkOfDetNeZero (harmonicAffineMat s)
    (by rw [harmonic_affine_det]; exact hy.ne')
  let g := a⁻¹ * klRotation β
  have he : harmonicPatchMap (s,β) = realClass g := by
    simp only [harmonicPatchMap,harmonicPolarPoint,harmonicAffine,dif_pos hy,g,map_mul,map_inv]
    rfl
  rw [he]
  change harmonicPatchRead g.val = (s,β)
  let y := 1+s.im
  have hm : harmonicAffineMat s * g.val = klRotationMat β := by
    change a.val * (a⁻¹ * klRotation β).val = (klRotation β).val
    rw [← Units.val_mul,mul_inv_cancel_left]
  have e (i j : Fin 2) := congrArg (fun M : RealMat => M i j) hm
  have e₁ := e 0 0
  have e₂ := e 0 1
  have e₃ := e 1 0
  have e₄ := e 1 1
  simp [harmonicAffineMat,klRotationMat,Matrix.mul_apply,Fin.sum_univ_two] at e₁ e₂ e₃ e₄
  have hd : y * g.val.det = 1 := by
    have hd := congrArg Matrix.det hm
    rw [Matrix.det_mul,harmonic_affine_det,klRotation_det] at hd
    exact hd
  let q := g.val 1 0 ^ 2 + g.val 1 1 ^ 2
  have hq : y^2 * q = 1 := by
    unfold q y
    rw [mul_add,← mul_pow,← mul_pow,e₃,e₄,neg_sq,sin_sq_add_cos_sq]
  have hn := right_ne_zero_of_mul (hq.trans_ne one_ne_zero)
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · change (g.val 0 0 * g.val 1 0 + g.val 0 1 * g.val 1 1)/q = s.re
    rw [div_eq_iff hn]
    unfold q
    linear_combination g.val 1 0 * e₁ + g.val 1 1 * e₂ - g.val 1 0 * e₄ + g.val 1 1 * e₃
  · change g.val.det / q - 1 = s.im
    rw [sub_eq_iff_eq_add,div_eq_iff hn,add_comm s.im]
    apply mul_left_cancel₀ (show y ≠ 0 from hy.ne')
    rw [hd,← mul_assoc,← sq]
    exact hq.symm
  change arctan (-g.val 1 0 / g.val 1 1) = β
  rw [← mul_div_mul_left _ _ hy.ne',mul_neg,e₃,e₄,neg_neg,← tan_eq_sin_div_cos,
    arctan_tan hb.1 hb.2]


def harmonicPatchTarget : Set RealPGL :=
  realClass '' {g : RealMatˣ | 0 < g.val.det ∧ g.val 1 1 ≠ 0}

theorem harmonic_patch_into {p : ℂ × ℝ} (h : p ∈ harmonicPatch) :
    harmonicPatchMap p ∈ harmonicPatchTarget := by
  rcases p with ⟨s,β⟩
  have hy : 0 < 1+s.im := h.1
  have hb : β ∈ Ioo (-(π/2)) (π/2) := h.2
  let a := Matrix.GeneralLinearGroup.mkOfDetNeZero (harmonicAffineMat s)
    (by rw [harmonic_affine_det]; exact hy.ne')
  let g := a⁻¹ * klRotation β
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · have hd : (1+s.im) * g.val.det = 1 := by
      rw [← harmonic_affine_det]
      change a.val.det * g.val.det = _
      rw [← Matrix.det_mul,← Units.val_mul,show a*g = klRotation β from mul_inv_cancel_left _ _]
      exact klRotation_det β
    exact (mul_pos_iff_of_pos_left hy).mp (hd.symm ▸ zero_lt_one)
  · have hm : harmonicAffineMat s * g.val = klRotationMat β := by
      change a.val * (a⁻¹ * klRotation β).val = (klRotation β).val
      rw [← Units.val_mul,mul_inv_cancel_left]
    have e := congrArg (fun M : RealMat => M 1 1) hm
    simp [harmonicAffineMat,klRotationMat,Matrix.mul_apply,Fin.sum_univ_two] at e
    exact right_ne_zero_of_mul (e.trans_ne (cos_pos_of_mem_Ioo hb).ne')
  · simp only [harmonicPatchMap,harmonicPolarPoint,harmonicAffine,dif_pos hy,g,map_mul,map_inv]
    rfl

theorem harmonic_patch_back {g : RealPGL} (h : g ∈ harmonicPatchTarget) :
    harmonicPatchInv g ∈ harmonicPatch ∧ harmonicPatchMap (harmonicPatchInv g) = g := by
  obtain ⟨a,⟨hd,hn⟩,rfl⟩ := h
  let M := a.val
  let q := M 1 0 ^ 2 + M 1 1 ^ 2
  have hq : 0 < q := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hn)
  let y := M.det / q
  let x := (M 0 0 * M 1 0 + M 0 1 * M 1 1) / q
  let β := arctan (-M 1 0 / M 1 1)
  let s : ℂ := ⟨x,y-1⟩
  have he : 1+s.im = y := by change 1+(y-1) = y; ring
  have hy : 0 < y := div_pos hd hq
  have hs : 0 < 1+s.im := he.symm ▸ hy
  change (s,β) ∈ harmonicPatch ∧ harmonicPolarPoint β s = realClass a
  refine ⟨⟨hs,arctan_mem_Ioo _⟩,?_⟩
  have hc : cos β ≠ 0 := (cos_arctan_pos _).ne'
  have ht : M 1 1 * sin β = -M 1 0 * cos β := by
    have h : tan β = -M 1 0 / M 1 1 := tan_arctan _
    rw [tan_eq_sin_div_cos,div_eq_div_iff hc hn,mul_comm] at h
    exact h
  let r : ℝˣ := Units.mk0 (y * M 1 1 / cos β) (div_ne_zero (mul_ne_zero hy.ne' hn) hc)
  have ec : r.val * cos β = y * M 1 1 := div_mul_cancel₀ _ hc
  have es : r.val * sin β = -(y * M 1 0) := by
    apply mul_right_cancel₀ hc
    rw [mul_right_comm,ec,mul_assoc,ht]
    ring
  have ea : M 0 0 - x * M 1 0 = y * M 1 1 := by
    unfold x y
    rw [Matrix.det_fin_two]
    field_simp
    unfold q
    ring
  have eb : M 0 1 - x * M 1 1 = -(y * M 1 0) := by
    unfold x y
    rw [Matrix.det_fin_two]
    field_simp
    unfold q
    ring
  have hm : harmonicAffineMat s * M = r.val • klRotationMat β := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [harmonicAffineMat,klRotationMat,Matrix.mul_apply,Fin.sum_univ_two,he,
        show s.re = x from rfl,ec,es] <;> linarith
  rw [harmonicPolarPoint,harmonicAffine,dif_pos hs,inv_mul_eq_iff_eq_mul,← map_mul]
  apply (QuotientGroup.eq (s:=realScalars)).mpr
  refine ⟨r,?_⟩
  rw [Units.val_mul,Units.val_mul]
  change ((klRotation β)⁻¹).val * (harmonicAffineMat s * M) = _
  rw [hm,Matrix.mul_smul,show klRotationMat β = (klRotation β).val from rfl,← Units.val_mul,inv_mul_cancel,Units.val_one]

theorem harmonic_patch_cont : ContinuousOn harmonicPatchMap harmonicPatch := by
  have hrot : Continuous klRotation := by
    have hv : Continuous (fun t => (klRotation t).val) := by
      change Continuous klRotationMat
      apply continuous_matrix
      intro i j
      fin_cases i <;> fin_cases j <;> simp [klRotationMat] <;> fun_prop
    refine Units.continuous_iff.mpr ⟨hv,?_⟩
    simp only [Matrix.coe_units_inv]
    apply continuous_iff_continuousAt.mpr
    intro t
    have hi : ContinuousAt Ring.inverse (klRotation t).val.det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (real_det_ne _)
    exact (continuousAt_matrix_inv _ hi).comp (f:=fun y => (klRotation y).val) hv.continuousAt
  have ha : ContinuousOn harmonicAffine harmonicUpper :=
    continuousOn_iff_continuous_restrict.mpr harmonic_affine_cont
  have hr : Continuous realClass := continuous_quot_mk
  exact (ha.comp continuous_fst.continuousOn (fun _ h => h.1)).inv.mul
    ((hr.comp (hrot.comp continuous_snd)).continuousOn)

theorem harmonic_patch_det_cont : Continuous (fun g : RealMatˣ => g.val.det) := by
  have hv : Continuous (fun g : RealMatˣ => g.val) := Units.continuous_val
  exact hv.matrix_det

theorem harmonic_patch_entry_cont (i j : Fin 2) : Continuous (fun g : RealMatˣ => g.val i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp (show Continuous (fun g : RealMatˣ => g.val) from Units.continuous_val))

theorem harmonic_patch_open : IsOpen harmonicPatchTarget := by
  have ho : IsOpenMap realClass := QuotientGroup.isOpenMap_coe
  exact ho _ ((isOpen_lt continuous_const harmonic_patch_det_cont).inter
    (isOpen_ne_fun (harmonic_patch_entry_cont 1 1) continuous_const))

theorem harmonic_patch_inv_cont : ContinuousOn harmonicPatchInv harmonicPatchTarget := by
  apply harmonic_patch_open.continuousOn_iff.mpr
  rintro _ ⟨a,⟨_,hn⟩,rfl⟩
  have hq : a.val 1 0 ^ 2 + a.val 1 1 ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hn)).ne'
  have h : ContinuousAt (harmonicPatchInv ∘ realClass) a := by
    change ContinuousAt (fun b : RealMatˣ => harmonicPatchRead b.val) a
    have e (i j) := (harmonic_patch_entry_cont i j).continuousAt (x:=a)
    have q := ((e 1 0).pow 2).add ((e 1 1).pow 2)
    have x := (((e 0 0).mul (e 1 0)).add ((e 0 1).mul (e 1 1))).div q hq
    have y := (harmonic_patch_det_cont.continuousAt.div q hq).sub (continuousAt_const (y:=(1:ℝ)))
    have t := continuous_arctan.continuousAt.comp ((e 1 0).neg.div (e 1 1) hn)
    exact (Complex.equivRealProdCLM.symm.continuous.continuousAt.comp (x.prodMk y)).prodMk t
  have ho : IsOpenMap realClass := QuotientGroup.isOpenMap_coe
  exact (show Tendsto harmonicPatchInv (map realClass (𝓝 a)) (𝓝 (harmonicPatchInv (realClass a)))
    by rw [tendsto_map'_iff]; exact h).mono_left (ho.nhds_le a)


def harmonicPatchHomeomorph : PartialHomeomorph (ℂ × ℝ) RealPGL where
  toFun := harmonicPatchMap
  invFun := harmonicPatchInv
  source := harmonicPatch
  target := harmonicPatchTarget
  map_source' _ h := harmonic_patch_into h
  map_target' _ h := (harmonic_patch_back h).1
  left_inv' _ h := harmonic_patch_left h
  right_inv' _ h := (harmonic_patch_back h).2
  open_source := (isOpen_lt continuous_const (continuous_const.add Complex.continuous_im)).prod
    isOpen_Ioo
  open_target := harmonic_patch_open
  continuousOn_toFun := harmonic_patch_cont
  continuousOn_invFun := harmonic_patch_inv_cont

def harmonicPatchExtend (f : ℂ × ℝ → ℂ) : RealPGL → ℂ :=
  harmonicPatchTarget.indicator (f ∘ harmonicPatchInv)

theorem harmonic_patch_value (f : ℂ × ℝ → ℂ) {p : ℂ × ℝ} (hp : p ∈ harmonicPatch) :
    harmonicPatchExtend f (harmonicPatchMap p) = f p := by
  rw [harmonicPatchExtend,indicator_of_mem (harmonic_patch_into hp),Function.comp_apply,
    harmonic_patch_left hp]

theorem harmonic_patch_extend (f : ℂ × ℝ → ℂ) (hf : ContinuousOn f harmonicPatch)
    {K : Set (ℂ × ℝ)} (hk : IsCompact K) (hu : K ⊆ harmonicPatch)
    (hs : ∀ p ∈ harmonicPatch, p ∉ K → f p = 0) :
    Continuous (harmonicPatchExtend f) ∧ HasCompactSupport (harmonicPatchExtend f) ∧
      tsupport (harmonicPatchExtend f) ⊆ harmonicPatchTarget := by
  have hc := hk.image_of_continuousOn (harmonic_patch_cont.mono hu)
  have hb : harmonicPatchMap '' K ⊆ harmonicPatchTarget := by
    rintro _ ⟨p,hp,rfl⟩
    exact harmonic_patch_into (hu hp)
  have he (g) (hg : g ∉ harmonicPatchMap '' K) : harmonicPatchExtend f g = 0 := by
    unfold harmonicPatchExtend
    by_cases ht : g ∈ harmonicPatchTarget
    · obtain ⟨h,e⟩ := harmonic_patch_back ht
      rw [indicator_of_mem ht,Function.comp_apply]
      exact hs _ h (fun h' => hg ⟨_,h',e⟩)
    exact indicator_of_not_mem ht _
  have hsupp : Function.support (harmonicPatchExtend f) ⊆ harmonicPatchMap '' K :=
    fun g h => Classical.byContradiction fun hg => h (he g hg)
  refine ⟨continuous_iff_continuousAt.mpr ?_,HasCompactSupport.intro hc he,
    (closure_minimal hsupp hc.isClosed).trans hb⟩
  intro g
  by_cases ht : g ∈ harmonicPatchTarget
  · have h := hf.comp harmonic_patch_inv_cont (fun _ h => (harmonic_patch_back h).1)
    apply (harmonic_patch_open.continuousOn_iff.mp h ht).congr
    filter_upwards [harmonic_patch_open.mem_nhds ht] with x hx
    exact (indicator_of_mem hx _).symm
  apply (continuousAt_const (y:=(0:ℂ))).congr
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds (show g ∉ harmonicPatchMap '' K
    from fun h => ht (hb h))] with x hx
  exact (he x hx).symm

/-- The factor y² compensates the hyperbolic area element. The radial
profile d is taken before multiplying by the polar radius. -/
def harmonicPatchKernel (n : ℕ) (d : ℝ × ℝ → ℂ) (p : ℂ × ℝ) : ℂ :=
  ((1+p.1.im:ℝ) : ℂ)^2 * d (‖p.1‖,p.2) * harmonicPolarWeight n p.2 p.1

theorem harmonic_patch_kernel (n : ℕ) (d : ℝ × ℝ → ℂ) (hd : Continuous d)
    {R B : ℝ} (hr : R < 1) (hb : B < π/2)
    (hs : ∀ r β, d (r,β) ≠ 0 → r ≤ R ∧ |β| ≤ B) :
    Continuous (harmonicPatchExtend (harmonicPatchKernel n d)) ∧
    HasCompactSupport (harmonicPatchExtend (harmonicPatchKernel n d)) ∧
    tsupport (harmonicPatchExtend (harmonicPatchKernel n d)) ⊆ harmonicPatchTarget := by
  let K := Metric.closedBall (0:ℂ) R ×ˢ Icc (-B) B
  refine harmonic_patch_extend _ ?_ (K:=K)
    ((isCompact_closedBall _ _).prod isCompact_Icc) ?_ ?_
  · have hy : Continuous (fun p : ℂ × ℝ => 1+p.1.im) :=
      continuous_const.add (Complex.continuous_im.comp continuous_fst)
    have hw : Continuous (fun p : ℂ × ℝ => Complex.exp (p.2 * Complex.I)^(n+1)) := by
      fun_prop
    have hc : Continuous (fun p : ℂ × ℝ => d (‖p.1‖,p.2)) :=
      hd.comp (continuous_fst.norm.prodMk continuous_snd)
    unfold harmonicPatchKernel harmonicPolarWeight
    refine (((Complex.continuous_ofReal.comp hy).pow 2).mul hc).continuousOn.mul
      ((ContinuousOn.inv₀ ((Complex.continuous_ofReal.comp
        (Real.continuous_sqrt.comp hy)).pow (n+1)).continuousOn ?_).mul
        (hw.continuousOn.inv₀ (fun _ _ => pow_ne_zero _ (Complex.exp_ne_zero _))))
    intro p hp
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp.1).ne')
  · intro p hp
    have h := hp.1
    rw [Metric.mem_closedBall,dist_zero_right] at h
    refine ⟨?_,(neg_lt_neg hb).trans_le hp.2.1,hp.2.2.trans_lt hb⟩
    change 0 < 1+p.1.im
    linarith [(abs_le.mp (Complex.abs_im_le_norm p.1)).1]
  · intro p _ hp
    have hz : d (‖p.1‖,p.2) = 0 := by
      by_contra h
      obtain ⟨h₁,h₂⟩ := hs _ _ h
      exact hp ⟨by simpa using h₁,abs_le.mp h₂⟩
    simp [harmonicPatchKernel,hz]

theorem harmonic_patch_cancel (n : ℕ) (d : ℝ × ℝ → ℂ) {r β : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) (hb : |β| < π/2) (θ : ℝ) :
    let s := circleMap 0 r θ
    (((1+s.im:ℝ) : ℂ)^2)⁻¹ *
        harmonicPatchExtend (harmonicPatchKernel n d) (harmonicPolarPoint β s) =
      d (r,β) * harmonicPolarWeight n β s := by
  intro s
  have hn : ‖s‖ = r := by rw [show s = circleMap 0 r θ from rfl,norm_circleMap_zero,abs_of_nonneg hr]
  have hy : 0 < 1+s.im := by linarith [(abs_le.mp (Complex.abs_im_le_norm s)).1]
  have hp : (s,β) ∈ harmonicPatch := ⟨hy,abs_lt.mp hb⟩
  change _ * harmonicPatchExtend _ (harmonicPatchMap (s,β)) = _
  rw [harmonic_patch_value _ hp,harmonicPatchKernel]
  dsimp only
  rw [hn,mul_assoc (((1+s.im:ℝ) : ℂ)^2),inv_mul_cancel_left₀
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hy.ne'))]

end QuadraticTwists.Hilbert.Hecke
