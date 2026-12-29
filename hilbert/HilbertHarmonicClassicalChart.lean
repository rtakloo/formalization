import HilbertHarmonicNormalizedCuspImage
import HilbertHarmonicPacketModular

/-! §22, lines 5094–5097. The real chart of a classical cusp form,
evaluated on the positive component. Its auxiliary extension by zero
to the other component is invariant under the determinant-one level. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Complex Filter Set
open scoped Classical Topology
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 250000
local notation "Forms" => ({z : ℂ // 0 < Complex.im z} → ℂ)
local notation "extU" => harmonicUpperExtension

def harmonicChartRow (A : RealMat) (i : Fin 2) (z : ℂ) : ℂ := (A i 0:ℂ)*z + A i 1

def harmonicChartPoint (A : RealMat) (z : ℂ) : ℂ :=
  harmonicChartRow A 0 z / harmonicChartRow A 1 z

theorem harmonic_chart_positive (A : RealMat) (hd : 0 < A.det) (z : ℂ) (hz : 0 < z.im) :
    harmonicChartRow A 1 z ≠ 0 ∧
    (harmonicChartPoint A z).im = A.det*z.im / ‖harmonicChartRow A 1 z‖^2 ∧
    0 < (harmonicChartPoint A z).im := by
  let u := harmonicChartRow A 0 z
  let v := harmonicChartRow A 1 z
  have eq : u.im*v.re - u.re*v.im = A.det*z.im := by
    simp [u,v,harmonicChartRow,Matrix.det_fin_two]
    ring
  have pos : 0 < u.im*v.re - u.re*v.im := eq.symm ▸ mul_pos hd hz
  have ne : v ≠ 0 := by
    intro h
    simp [h] at pos
  have im : (u/v).im = A.det*z.im / ‖v‖^2 := by
    rw [div_im,← sub_div,eq,normSq_eq_norm_sq]
  have hp : 0 < (u/v).im := by
    rw [im]
    exact div_pos (mul_pos hd hz) (pow_pos (norm_pos_iff.mpr ne) _)
  exact ⟨ne,im,hp⟩

def harmonicChartSlash (n : ℕ) (f : Forms) (A : RealMat) (z : ℂ) : ℂ :=
  if 0 < A.det then
    (A.det:ℂ)^(n+2) / (harmonicChartRow A 1 z)^(2*(n+2)) * extU f (harmonicChartPoint A z)
  else 0

theorem harmonic_chart_scalar (n : ℕ) (f : Forms) (A : RealMat) (a : ℝˣ) (z : ℂ) :
    harmonicChartSlash n f (a.val • A) z = harmonicChartSlash n f A z := by
  have ne := ofReal_ne_zero.mpr a.ne_zero
  have row (i) : harmonicChartRow (a.val • A) i z = (a.val:ℂ) * harmonicChartRow A i z := by
    simp only [harmonicChartRow,Matrix.smul_apply,smul_eq_mul,ofReal_mul]
    ring
  have point : harmonicChartPoint (a.val • A) z = harmonicChartPoint A z := by
    rw [harmonicChartPoint,harmonicChartPoint,row,row,mul_div_mul_left _ _ ne]
  simp only [harmonicChartSlash,Matrix.det_smul,Fintype.card_fin,
    mul_pos_iff_of_pos_left (sq_pos_of_ne_zero a.ne_zero),point,row]
  split
  · rw [ofReal_mul,ofReal_pow,mul_pow,mul_pow (a.val:ℂ),pow_mul (a.val:ℂ) 2 (n+2),
      mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ ne))]
  rfl

/-- The weight factor for a product separates at the intermediate point. -/
theorem harmonic_chart_mul (n : ℕ) (f : Forms) (A B : RealMat) (hb : 0 < B.det)
    (z : ℂ) (hz : 0 < z.im) :
    harmonicChartSlash n f (A*B) z =
      ((B.det:ℂ)^(n+2) / harmonicChartRow B 1 z ^ (2*(n+2))) *
        harmonicChartSlash n f A (harmonicChartPoint B z) := by
  have ne := (harmonic_chart_positive B hb z hz).1
  have row (i) : harmonicChartRow (A*B) i z =
      harmonicChartRow A i (harmonicChartPoint B z) * harmonicChartRow B 1 z := by
    change harmonicChartRow (A*B) i z =
      ((A i 0:ℂ)*harmonicChartPoint B z + A i 1) * harmonicChartRow B 1 z
    rw [harmonicChartPoint,add_mul,mul_assoc,div_mul_cancel₀ _ ne]
    simp only [harmonicChartRow,Matrix.mul_apply,Fin.sum_univ_two,ofReal_add,ofReal_mul]
    ring
  have point : harmonicChartPoint (A*B) z = harmonicChartPoint A (harmonicChartPoint B z) := by
    change harmonicChartRow (A*B) 0 z / harmonicChartRow (A*B) 1 z =
      harmonicChartRow A 0 (harmonicChartPoint B z) / harmonicChartRow A 1 (harmonicChartPoint B z)
    rw [row,row,mul_div_mul_right _ _ ne]
  simp only [harmonicChartSlash,Matrix.det_mul,mul_pos_iff_of_pos_right hb,point,row]
  split
  · rw [ofReal_mul,mul_pow,mul_pow (harmonicChartRow A 1 _),← div_mul_div_comm]
    ring
  rw [mul_zero]

/-- The real chart descends through all nonzero real scalar matrices. -/
def harmonicClassicalChart (n : ℕ) (f : Forms) : RealPGL → ℂ :=
  realDescend (fun A => harmonicChartSlash n f A I) (fun A a => harmonic_chart_scalar n f A a I)

theorem harmonic_chart_norm (n : ℕ) (f : Forms) (g : RealMatˣ) (hg : 0 < g.val.det) :
    ‖harmonicClassicalChart n f (realClass g)‖ =
      (harmonicChartPoint g.val I).im^(n+2) * ‖extU f (harmonicChartPoint g.val I)‖ := by
  have im := (harmonic_chart_positive g.val hg I (by simp)).2.1
  change ‖harmonicChartSlash n f g.val I‖ = _
  rw [harmonicChartSlash,if_pos hg,norm_mul,norm_div,norm_pow,norm_pow,norm_real,
    Real.norm_of_nonneg hg.le,im,I_im,mul_one,div_pow,pow_mul]

theorem harmonic_chart_rotation (n : ℕ) (f : Forms) (g : RealPGL) (θ : ℝ) :
    harmonicClassicalChart n f (g * realClass (klRotation θ)) =
      exp (θ*I)^(2*(n+2)) * harmonicClassicalChart n f g := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective g
  have det := klRotation_det θ
  have pos : 0 < (klRotationMat θ).det := by rw [det]; exact zero_lt_one
  have den : harmonicChartRow (klRotationMat θ) 1 I = (exp (θ*I))⁻¹ := by
    change (↑(-Real.sin θ):ℂ)*I + Real.cos θ = (exp (θ*I))⁻¹
    rw [← exp_neg,← neg_mul (θ:ℂ) I,exp_mul_I,Complex.cos_neg,Complex.sin_neg,
      ofReal_neg,ofReal_sin,ofReal_cos,add_comm]
  have pt : harmonicChartPoint (klRotationMat θ) I = I := by
    rw [harmonicChartPoint,div_eq_iff (harmonic_chart_positive _ pos I (by simp)).1]
    change (Real.cos θ:ℂ)*I + Real.sin θ = I * ((↑(-Real.sin θ):ℂ)*I + Real.cos θ)
    rw [ofReal_neg]
    linear_combination (Real.sin θ:ℂ) * I_sq
  rw [show QuotientGroup.mk a = realClass a from rfl,← map_mul]
  change harmonicChartSlash n f (a * klRotation θ).val I =
    exp (θ*I)^(2*(n+2)) * harmonicChartSlash n f a.val I
  rw [Units.val_mul,show (klRotation θ).val = klRotationMat θ from rfl,
    harmonic_chart_mul n f _ _ pos I (by simp),pt,det,den,ofReal_one,one_pow,
    inv_pow,one_div,inv_inv]

theorem harmonic_chart_affine (n : ℕ) (f : Forms) (g : RealMatˣ) (z : ℂ) (hz : 0 < z.im) :
    harmonicClassicalChart n f (realClass g * (harmonicAffine (z-I))⁻¹) =
      (z.im:ℂ)^(n+2) * harmonicChartSlash n f g.val z := by
  obtain ⟨u,hu,eq⟩ := harmonic_real_section z hz
  have det : u.val.det = z.im := by simp [hu,Matrix.det_fin_two]
  have den : harmonicChartRow u.val 1 I = 1 := by simp [hu,harmonicChartRow]
  have pt : harmonicChartPoint u.val I = z := by
    rw [harmonicChartPoint,den,div_one,harmonicChartRow,hu]
    change (z.im:ℂ)*I+z.re = z
    rw [add_comm,re_add_im]
  rw [← eq,← map_mul]
  change harmonicChartSlash n f (g*u).val I = _
  rw [Units.val_mul,harmonic_chart_mul n f _ _ (by rwa [det]) I (by simp),
    det,den,pt,one_pow,div_one]

theorem harmonic_chart_lift (n : ℕ) (f : Forms) (z : ℂ) (hz : 0 < z.im) :
    ((Real.sqrt z.im:ℂ)^(2*(n+2)))⁻¹ *
      harmonicClassicalChart n f ((harmonicRealLift (z-I)).2 Rat.infinitePlace) = f ⟨z,hz⟩ := by
  have h := harmonic_chart_affine n f 1 z hz
  rw [map_one,one_mul,Units.val_one] at h
  have one : harmonicChartSlash n f 1 z = f ⟨z,hz⟩ := by
    simp [harmonicChartSlash,harmonicChartPoint,harmonicChartRow,harmonicUpperExtension,hz]
  change _ * harmonicClassicalChart n f (harmonicAffine (z-I))⁻¹ = _
  rw [h,one,pow_mul,← ofReal_pow,Real.sq_sqrt hz.le,
    inv_mul_cancel_left₀ (pow_ne_zero _ (ofReal_ne_zero.mpr hz.ne'))]

variable {N n : ℕ} {f : Forms} {b₀ : ℕ → ℂ}

/-- The prescribed classical left action becomes invariance of the chart. -/
theorem harmonic_chart_level (hf : harmonicNormalizedCusp N (2*(n+2)) f b₀)
    (a b c d : ℤ) (det : a*d-b*c = 1) (dv : (N:ℤ) ∣ c) (g : RealPGL) :
    harmonicClassicalChart n f (realClass (harmonicIntegralUnit ℝ a b c d det) * g) =
      harmonicClassicalChart n f g := by
  let A := (harmonicIntegralUnit ℝ a b c d det).val
  have mat : A = !![(a:ℝ),b;c,d] := rfl
  have hd : A.det = 1 := by simp [mat,Matrix.det_fin_two,← Int.cast_mul,← Int.cast_sub,det]
  have slash (z : ℂ) (hz : 0 < z.im) : harmonicChartSlash n f A z = extU f z := by
    have pos : 0 < A.det := by rw [hd]; exact zero_lt_one
    have ne := (harmonic_chart_positive A pos z hz).1
    have den : harmonicChartRow A 1 z = (c:ℂ)*z+d := by simp [mat,harmonicChartRow]
    have pt : harmonicChartPoint A z = ((a:ℂ)*z+b)/((c:ℂ)*z+d) := by
      simp [mat,harmonicChartPoint,harmonicChartRow]
    obtain ⟨hw,eq⟩ := (hf.2.2.2 a b c d det).1 dv ⟨z,hz⟩
    have law : extU f (harmonicChartPoint A z) =
        harmonicChartRow A 1 z ^ (2*(n+2)) * extU f z := by
      rw [pt,den,harmonicUpperExtension,dif_pos hw,harmonicUpperExtension,dif_pos hz]
      exact eq
    rw [harmonicChartSlash,if_pos pos,hd,ofReal_one,one_pow,law,one_div,
      inv_mul_cancel_left₀ (pow_ne_zero _ ne)]
  obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective g
  rw [show QuotientGroup.mk u = realClass u from rfl,← map_mul]
  change harmonicChartSlash n f (A*u.val) I = harmonicChartSlash n f u.val I
  by_cases hu : 0 < u.val.det
  · rw [harmonic_chart_mul n f A u.val hu I (by simp),
      slash _ (harmonic_chart_positive _ hu I (by simp)).2.2,harmonicChartSlash,if_pos hu]
  simp [harmonicChartSlash,Matrix.det_mul,hd,hu]

theorem harmonic_chart_slash_hol (hf : harmonicNormalizedCusp N (2*(n+2)) f b₀)
    (A : RealMat) :
    DifferentiableOn ℂ (harmonicChartSlash n f A) {z : ℂ | 0 < z.im} := by
  by_cases h : 0 < A.det
  · intro z hz
    obtain ⟨ne,_,pos⟩ := harmonic_chart_positive A h z hz
    have up : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
    have row (i : Fin 2) : DifferentiableAt ℂ (harmonicChartRow A i) z := by
      unfold harmonicChartRow
      fun_prop
    have dm : DifferentiableAt ℂ (harmonicChartPoint A) z := (row 0).div (row 1) ne
    have df := (hf.1 _ pos).differentiableAt (up.mem_nhds pos)
    have fac : DifferentiableAt ℂ
        (fun t => (A.det:ℂ)^(n+2) / harmonicChartRow A 1 t ^ (2*(n+2))) z :=
      (differentiableAt_const ((A.det:ℂ)^(n+2))).div ((row 1).pow (2*(n+2))) (pow_ne_zero _ ne)
    unfold harmonicChartSlash
    simp only [if_pos h]
    exact (fac.mul (df.comp z dm)).differentiableWithinAt
  unfold harmonicChartSlash
  simp [h,differentiableOn_const]

/-- The normalized affine orbit is the holomorphic slash evaluated at i+s. -/
theorem harmonic_chart_arch (hf : harmonicNormalizedCusp N (2*(n+2)) f b₀)
    (g : RealPGL) :
    (∀ θ : ℝ, harmonicClassicalChart n f (g * realClass (klRotation θ)) =
      exp (θ*I)^(2*(n+1)+1+1) * harmonicClassicalChart n f g) ∧
    DifferentiableOn ℂ (fun s : ℂ => ((Real.sqrt (1+s.im):ℂ)^(2*(n+1)+1+1))⁻¹ *
      harmonicClassicalChart n f (g * (harmonicAffine s)⁻¹)) harmonicUpper := by
  rw [show 2*(n+1)+1+1 = 2*(n+2) by omega]
  refine ⟨harmonic_chart_rotation n f g,?_⟩
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective g
  have maps : MapsTo (fun s => s+I) harmonicUpper {z : ℂ | 0 < z.im} := by
    intro s hs
    change 0 < (s+I).im
    simpa [add_comm] using (show 0 < 1+s.im from hs)
  refine ((harmonic_chart_slash_hol hf a.val).comp
    (differentiable_id.add_const I).differentiableOn maps).congr ?_
  intro s hs
  have h := harmonic_chart_affine n f a (s+I) (maps hs)
  have pos : 0 < 1+s.im := hs
  rw [add_sub_cancel_right,add_im,I_im,add_comm s.im] at h
  change ((Real.sqrt (1+s.im):ℂ)^(2*(n+2)))⁻¹ *
    harmonicClassicalChart n f (realClass a * (harmonicAffine s)⁻¹) =
    harmonicChartSlash n f a.val (s+I)
  rw [h,pow_mul,← ofReal_pow,Real.sq_sqrt pos.le,
    inv_mul_cancel_left₀ (pow_ne_zero _ (ofReal_ne_zero.mpr pos.ne'))]

/-- Continuity on both components of the real projective group. -/
theorem harmonic_chart_continuous (hf : harmonicNormalizedCusp N (2*(n+2)) f b₀) :
    Continuous (harmonicClassicalChart n f) := by
  apply (QuotientGroup.isQuotientMap_mk realScalars).continuous_iff.mpr
  change Continuous (fun a : RealMatˣ => harmonicChartSlash n f a.val I)
  have hv : Continuous (fun a : RealMatˣ => a.val) := Units.continuous_val
  have entry (i j : Fin 2) : Continuous (fun a : RealMatˣ => a.val i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hv)
  have det : Continuous (fun a : RealMatˣ => a.val.det) := by
    simp only [Matrix.det_fin_two]
    exact ((entry 0 0).mul (entry 1 1)).sub ((entry 0 1).mul (entry 1 0))
  have row (i : Fin 2) : Continuous (fun a : RealMatˣ => harmonicChartRow a.val i I) :=
    ((continuous_ofReal.comp (entry i 0)).mul (continuous_const (y := I))).add
      (continuous_ofReal.comp (entry i 1))
  apply continuous_iff_continuousAt.mpr
  intro a
  rcases lt_or_gt_of_ne (real_det_ne a) with ha|ha
  · refine (continuousAt_const (y := (0:ℂ))).congr ?_
    filter_upwards [det.continuousAt.eventually (gt_mem_nhds ha)] with b hb
    exact (if_neg (not_lt.mpr (le_of_lt hb))).symm
  obtain ⟨ne,_,pos⟩ := harmonic_chart_positive a.val ha I (by simp)
  have pt : ContinuousAt (fun b : RealMatˣ => harmonicChartPoint b.val I) a :=
    (row 0).continuousAt.div (row 1).continuousAt ne
  have up : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have df := (hf.1 _ pos).differentiableAt (up.mem_nhds pos)
  have fac : ContinuousAt (fun b : RealMatˣ =>
      (b.val.det:ℂ)^(n+2) / harmonicChartRow b.val 1 I ^ (2*(n+2))) a :=
    ((continuous_ofReal.comp det).pow (n+2)).continuousAt.div ((row 1).pow (2*(n+2))).continuousAt
      (pow_ne_zero _ ne)
  refine (fac.mul (df.continuousAt.comp_of_eq pt rfl)).congr ?_
  filter_upwards [det.continuousAt.eventually (lt_mem_nhds ha)] with b hb
  exact (if_pos hb).symm

end QuadraticTwists.Hilbert.Hecke
