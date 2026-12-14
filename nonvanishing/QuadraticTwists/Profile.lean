import QuadraticTwists.SaddleGeometry
import QuadraticTwists.WindowJets
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Uniform mixed derivatives after the hyperbolic substitution -/
noncomputable section
namespace QuadraticTwists.SaddleGeometry
open Real Arithmetic Arithmetic.Sieve DoublePoisson SaddleSum
open Frequency.Amplitude (axis axis_zero axis_diff axis_supp axis_cont axis_bound)
open Set Filter Topology
open scoped ContDiff

namespace Profile

def radius := 1 + 2*sinh ((log 2 + 2)/2)

theorem radius_ge : 1 ≤ radius := by
  unfold radius
  have hh : 0 ≤ sinh ((log 2 + 2)/2) :=
    Real.sinh_nonneg_iff.mpr (by linarith [Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)])
  linarith

theorem support {w h z : ℝ} (hz : |z| ≤ 2) (hw : 0 < w)
    (hx : 1/2 ≤ exp (log w+offset z h) ∧ exp (log w+offset z h) ≤ 2)
    (hy : 1/2 ≤ exp (log w-offset z h) ∧ exp (log w-offset z h) ≤ 2) :
    1/2 ≤ w ∧ w ≤ 2 ∧ |h| ≤ radius := by
  rw [← Real.log_le_log_iff (by norm_num) (by positivity), ← Real.log_le_log_iff
    (by positivity : 0 < exp (log w+offset z h)) (by norm_num), log_exp,log_div
      (by norm_num) (by norm_num),log_one] at hx
  rw [← Real.log_le_log_iff (by norm_num) (by positivity), ← Real.log_le_log_iff
    (by positivity : 0 < exp (log w-offset z h)) (by norm_num), log_exp,log_div
      (by norm_num) (by norm_num),log_one] at hy
  have hl := abs_le.mp hz
  refine ⟨(log_le_log_iff (by norm_num) hw).mp ?_,
    (log_le_log_iff hw (by norm_num)).mp (by linarith),?_⟩
  · rw [log_div (by norm_num) (by norm_num),log_one]; linarith
  · have h₁ : (offset z h-z)/2 ≤ (log 2+2)/2 := by linarith
    have h₂ : -((offset z h-z)/2) ≤ (log 2+2)/2 := by linarith
    have hh := Real.sinh_le_sinh.mpr h₂
    rw [Real.sinh_neg] at hh
    rw [abs_le,radius]
    constructor <;> linarith [offset_inv z h,Real.sinh_le_sinh.mpr h₁]

structure Params where
  J : Instance
  L : Instance
  a : ℝ
  b : ℝ
  z : ℝ
  pa : 0 < a
  pb : 0 < b
  hz : |z| ≤ 2
  hj : 4 ≤ K J
  hl : 4 ≤ K L

abbrev Fn := ℝ → ℝ
def lower (c : Fn) := fun w => c w * w⁻¹
def raise (d : Fn) := fun h => d h * jacobian h

def raw (P : Params) (c d : Fn) (m n : ℕ) (w h : ℝ) : ℝ :=
  if 0 < w then c w * d h * axis P.J P.a m (log w + offset P.z h) *
    axis P.L P.b n (log w - offset P.z h) else 0

def row (P : Params) : ℕ → Fn → Fn → ℕ → ℕ → ℝ → ℝ → ℝ
  | 0,c,d,m,n => raw P c d m n
  | j+1,c,d,m,n => fun w h =>
    row P j c (deriv d) m n w h + row P j c (raise d) (m+1) n w h -
      row P j c (raise d) m (n+1) w h

def family (P : Params) : ℕ → ℕ → Fn → Fn → ℕ → ℕ → ℝ → ℝ → ℝ
  | 0,j,c,d,m,n => row P j c d m n
  | i+1,j,c,d,m,n => fun w h =>
    family P i j (deriv c) d m n w h + family P i j (lower c) d (m+1) n w h +
      family P i j (lower c) d m (n+1) w h

def Good (c : Fn) := ∀ w, 0 < w → ContDiffAt ℝ ∞ c w
variable {c d : Fn} {w h : ℝ}

theorem gd (hc : Good c) : Good (deriv c) := by
  intro w hw
  have hs : ContDiffOn ℝ ∞ c (Ioi 0) := fun x hx => (hc x hx).contDiffWithinAt
  exact ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp hs).2.contDiffAt
    (isOpen_Ioi.mem_nhds hw)

theorem gl (hc : Good c) : Good (lower c) := by
  intro w hw
  exact (hc w hw).mul (contDiffAt_id.inv hw.ne')

theorem js : ContDiff ℝ ∞ jacobian := by
  unfold jacobian
  exact (contDiff_const.add ((contDiff_id.div_const _).pow 2)).sqrt
    (fun x => by simp only [id_eq]; positivity) |>.inv (fun x => by simp only [id_eq]; positivity)

theorem gr (hd : ContDiff ℝ ∞ d) : ContDiff ℝ ∞ (raise d) := hd.mul js

theorem raw_w (P : Params) (hc : Good c) (d : Fn) (m n : ℕ) (hw : 0 < w) (h : ℝ) :
    HasDerivAt (fun x => raw P c d m n x h)
      (raw P (deriv c) d m n w h + raw P (lower c) d (m+1) n w h +
        raw P (lower c) d m (n+1) w h) w := by
  have hw' := Real.hasDerivAt_log hw.ne'
  have hx := (axis_diff P.J P.pa m _).comp w (hw'.add_const (offset P.z h))
  have hy := (axis_diff P.L P.pb n _).comp w (hw'.sub_const (offset P.z h))
  have h₁ := ((hc w hw).differentiableAt (by simp)).hasDerivAt
  have h₂ := (((h₁.mul_const (d h)).mul hx).mul hy)
  simp only [raw,if_pos hw,lower]
  refine (HasDerivAt.congr_of_eventuallyEq ?_ (f := fun x => c x * d h *
    axis P.J P.a m (log x + offset P.z h) * axis P.L P.b n (log x - offset P.z h)) ?_)
  · convert h₂ using 1
    simp only [Function.comp_apply]
    ring
  · filter_upwards [eventually_gt_nhds hw] with x hx'
    rw [if_pos hx']

theorem raw_h (P : Params) (c : Fn) (hd : ContDiff ℝ ∞ d) (m n : ℕ) (hw : 0 < w) (h : ℝ) :
    HasDerivAt (raw P c d m n w) (raw P c (deriv d) m n w h +
      raw P c (raise d) (m+1) n w h - raw P c (raise d) m (n+1) w h) h := by
  have hh := offset_derivative P.z h
  have hx := (axis_diff P.J P.pa m _).comp h (hh.const_add (log w))
  have hy := (axis_diff P.L P.pb n _).comp h (hh.const_sub (log w))
  have h₁ := (hd.differentiable (by simp) h).hasDerivAt
  have h₂ := (((h₁.const_mul (c w)).mul hx).mul hy)
  unfold raw raise
  simp only [if_pos hw]
  convert h₂ using 1
  simp only [Function.comp_apply]
  ring

theorem row_w (P : Params) (hc : Good c) (d : Fn) (m n j : ℕ) (hw : 0 < w) (h : ℝ) :
    HasDerivAt (fun x => row P j c d m n x h)
      (row P j (deriv c) d m n w h + row P j (lower c) d (m+1) n w h +
        row P j (lower c) d m (n+1) w h) w := by
  induction j generalizing d m n with
  | zero => exact raw_w P hc d m n hw h
  | succ j ih =>
    simp only [row]
    convert ((ih (deriv d) m n).add (ih (raise d) (m+1) n)).sub
      (ih (raise d) m (n+1)) using 1
    ring

theorem row_h (P : Params) (c : Fn) (hd : ContDiff ℝ ∞ d) (m n j : ℕ) (hw : 0 < w) (h : ℝ) :
    HasDerivAt (row P j c d m n w) (row P (j+1) c d m n w h) h := by
  induction j generalizing d m n with
  | zero => exact raw_h P c hd m n hw h
  | succ j ih =>
    exact ((ih (contDiff_infty_iff_deriv.mp hd).2 m n).add (ih (gr hd) (m+1) n)).sub
      (ih (gr hd) m (n+1))

theorem family_w (P : Params) (hc : Good c) (d : Fn) (m n i j : ℕ) (hw : 0 < w) (h : ℝ) :
    HasDerivAt (fun x => family P i j c d m n x h)
      (family P (i+1) j c d m n w h) w := by
  induction i generalizing c m n with
  | zero => exact row_w P hc d m n j hw h
  | succ i ih =>
    exact ((ih (gd hc) m n).add (ih (gl hc) (m+1) n)).add (ih (gl hc) m (n+1))

theorem family_h (P : Params) (c : Fn) (hd : ContDiff ℝ ∞ d) (m n i j : ℕ) (hw : 0 < w) (h : ℝ) :
    HasDerivAt (family P i j c d m n w) (family P i (j+1) c d m n w h) h := by
  induction i generalizing c m n with
  | zero => exact row_h P c hd m n j hw h
  | succ i ih =>
    exact ((ih (deriv c) m n).add (ih (lower c) (m+1) n)).add (ih (lower c) m (n+1))

structure Controlled (F : Params → ℝ → ℝ → ℝ) : Prop where
  supp : ∀ P w h, F P w h ≠ 0 → 1/2 ≤ w ∧ w ≤ 2 ∧ |h| ≤ radius
  cont : ∀ P, Continuous (Function.uncurry (F P))
  bound : ∃ C : ℝ, ∀ P w h, |F P w h| ≤ C

theorem add {F G : Params → ℝ → ℝ → ℝ} (hf : Controlled F) (hg : Controlled G) :
    Controlled (fun P w h => F P w h + G P w h) := by
  constructor
  · intro P w h hp
    by_cases hx : F P w h = 0
    · rw [hx,zero_add] at hp
      exact hg.supp _ _ _ hp
    exact hf.supp _ _ _ hx
  · exact fun P => (hf.cont P).add (hg.cont P)
  · obtain ⟨M,hm⟩ := hf.bound
    obtain ⟨N,hn⟩ := hg.bound
    exact ⟨M+N,fun P w h => (abs_add_le _ _).trans (add_le_add (hm P w h) (hn P w h))⟩

theorem sub {F G : Params → ℝ → ℝ → ℝ} (hf : Controlled F) (hg : Controlled G) :
    Controlled (fun P w h => F P w h - G P w h) := by
  constructor
  · intro P w h hp
    by_cases hx : G P w h = 0
    · rw [hx,sub_zero] at hp
      exact hf.supp _ _ _ hp
    exact hg.supp _ _ _ hx
  · exact fun P => (hf.cont P).sub (hg.cont P)
  · obtain ⟨M,hm⟩ := hf.bound
    obtain ⟨N,hn⟩ := hg.bound
    exact ⟨M+N,fun P w h => (abs_sub _ _).trans (add_le_add (hm P w h) (hn P w h))⟩

theorem raw_supp (P : Params) (m n : ℕ) (hn : raw P c d m n w h ≠ 0) :
    1/2 ≤ w ∧ w ≤ 2 ∧ |h| ≤ radius := by
  by_cases hw : 0 < w
  · rw [raw,if_pos hw] at hn
    exact support P.hz hw
      (axis_supp _ P.pa _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul hn)))
      (axis_supp _ P.pb _ _ (right_ne_zero_of_mul hn))
  exact (hn (if_neg hw)).elim

theorem raw_cont (P : Params) (hc : Good c) (hd : ContDiff ℝ ∞ d) (m n : ℕ) :
    Continuous (Function.uncurry (raw P c d m n)) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases hw : 0 < p.1
  · have ho : Continuous (fun p : ℝ × ℝ => offset P.z p.2) := by
      unfold offset
      exact continuous_const.add (continuous_const.mul (Real.continuous_arsinh.comp
        (continuous_snd.div_const _)))
    have hl : ContinuousAt (fun p : ℝ × ℝ => log p.1) p :=
      continuous_fst.continuousAt.log hw.ne'
    have hx := (axis_cont P.J P.pa m).continuousAt.comp (x:=p) (hl.add ho.continuousAt)
    have hy := (axis_cont P.L P.pb n).continuousAt.comp (x:=p) (hl.sub ho.continuousAt)
    have h₁ : ContinuousAt (fun p : ℝ × ℝ => c p.1) p :=
      (hc p.1 hw).continuousAt.comp continuous_fst.continuousAt
    apply (((h₁.mul (hd.continuous.comp continuous_snd).continuousAt).mul hx).mul hy).congr
    filter_upwards [continuous_fst.continuousAt (eventually_gt_nhds hw)] with x hx'
    change 0 < x.1 at hx'
    simp only [Function.comp_def,Function.uncurry,raw,if_pos hx']
  · apply (continuousAt_const (y := (0:ℝ))).congr
    have hl : p.1 < 1/2 := by linarith
    filter_upwards [continuous_fst.continuousAt (eventually_lt_nhds hl)] with x hx'
    change x.1 < 1/2 at hx'
    have he : raw P c d m n x.1 x.2 = 0 := by_contra fun hh =>
      not_le.mpr hx' (raw_supp P m n hh).1
    exact he.symm

theorem raw_control (H : MellinBounds.Inputs) (hc : Good c) (hd : ContDiff ℝ ∞ d) (m n : ℕ) :
    Controlled (fun P => raw P c d m n) := by
  refine ⟨fun P _ _ => raw_supp P m n, fun P => raw_cont P hc hd m n,?_⟩
  have hs : ContinuousOn c (Icc (1/2) 2) :=
    fun x hx => (hc x ((by norm_num : (0:ℝ)<1/2).trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨C,h₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hs
  obtain ⟨D,h₂⟩ := (isCompact_Icc (a := -radius) (b := radius)).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  obtain ⟨E,he⟩ := Frequency.Amplitude.cutoff_bounds
  let Z := Frequency.Amplitude.combine E Frequency.Amplitude.amount
  refine ⟨max 0 (C*D*Z m*Z n),?_⟩
  intro P w h
  by_cases hh : raw P c d m n w h = 0
  · rw [hh,abs_zero]
    exact le_max_left _ _
  obtain ⟨h₀,h₃,h₄⟩ := raw_supp P m n hh
  have hw : 0 < w := by linarith
  have hw' : |c w| ≤ C := by simpa only [Real.norm_eq_abs] using h₁ w ⟨h₀,h₃⟩
  have hh' : |d h| ≤ D := by simpa only [Real.norm_eq_abs] using h₂ h (abs_le.mp h₄)
  have hp := mul_le_mul hw' hh' (abs_nonneg _) ((abs_nonneg _).trans hw')
  have hq := mul_le_mul hp (axis_bound H _ P.hj P.pa he m (log w+offset P.z h))
    (abs_nonneg _) ((by positivity : 0 ≤ |c w| * |d h|).trans hp)
  rw [raw,if_pos hw,abs_mul,abs_mul,abs_mul]
  exact (mul_le_mul hq (axis_bound H _ P.hl P.pb he n (log w-offset P.z h)) (abs_nonneg _)
    ((by positivity : 0 ≤ |c w| * |d h| * |axis P.J P.a m (log w + offset P.z h)|).trans hq)).trans
    (le_max_right _ _)

theorem control (H : MellinBounds.Inputs) (hc : Good c) (hd : ContDiff ℝ ∞ d) (m n i j : ℕ) :
    Controlled (fun P => family P i j c d m n) := by
  induction i generalizing c m n with
  | zero =>
    simp only [family]
    induction j generalizing d m n with
    | zero => exact raw_control H hc hd m n
    | succ j ih =>
      exact sub (add (ih (contDiff_infty_iff_deriv.mp hd).2 m n) (ih (gr hd) (m+1) n))
        (ih (gr hd) m (n+1))
  | succ i ih =>
    exact add (add (ih (gd hc) m n) (ih (gl hc) (m+1) n)) (ih (gl hc) m (n+1))

def first (w : ℝ) := w⁻¹
theorem start : Good first :=
  fun _ hw => contDiffAt_id.inv hw.ne'

def F (P : Params) (i j : ℕ) (w h : ℝ) := family P i j first jacobian 0 0 w h

theorem controlled (H : MellinBounds.Inputs) (i j : ℕ) :
    Controlled (fun P => F P i j) := control H start js 0 0 i j

theorem first_w (H : MellinBounds.Inputs) (P : Params) (i j : ℕ) (w h : ℝ) :
    HasDerivAt (fun x => F P i j x h) (F P (i+1) j w h) w := by
  by_cases hw : 0 < w
  · exact family_w P start jacobian _ _ _ _ hw h
  have hs : w < 1/2 := by linarith
  have he : F P (i+1) j w h = 0 := by_contra fun hh =>
    not_le.mpr hs ((controlled H (i+1) j).supp P w h hh).1
  rw [he]
  apply (hasDerivAt_const w (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds hs] with x hx
  exact by_contra fun hh => not_le.mpr hx ((controlled H i j).supp P x h hh).1

theorem first_h (H : MellinBounds.Inputs) (P : Params) (i j : ℕ) (w h : ℝ) :
    HasDerivAt (F P i j w) (F P i (j+1) w h) h := by
  by_cases hw : 0 < w
  · exact family_h P first js _ _ _ _ hw h
  have hs : w < 1/2 := by linarith
  have he : F P i (j+1) w h = 0 := by_contra fun hh =>
    not_le.mpr hs ((controlled H i (j+1)).supp P w h hh).1
  rw [he]
  apply (hasDerivAt_const h (0:ℝ)).congr_of_eventuallyEq
  exact Eventually.of_forall fun x => by_contra fun hh =>
    not_le.mpr hs ((controlled H i j).supp P w x hh).1

def params (J L : Instance) (hj : 4 ≤ K J) (he : K J = K L) (Q u : ℕ) (hu : 0 < u)
    (t : Triple) (b : Grid) (hz : |center Q t b| ≤ 2) : Params :=
  ⟨J,L,u*M b,N b,center Q t b,mul_pos (Nat.cast_pos.mpr hu) (pm b),pn b,hz,hj,hj.trans_eq he⟩

theorem amp_zero (J L : Instance) (u : ℕ) (b : Grid) (z : ℝ) (hw : w ≤ 0) :
    amp J L u b w z = 0 := by
  have hs : Dyadic.cut b.1 (Angular.X (M b) w z) = 0 := by_contra fun hh =>
    not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (pm b).le hw) (exp_pos z).le)
      ((half_pos (pm b)).trans (Dyadic.cut_support hh).1)
  simp [amp,Angular.amp,Dyadic.box,hs]

theorem formula (J L : Instance) (hj : 4 ≤ K J) (he : K J = K L) (Q u : ℕ) (hu : 0 < u)
    (t : Triple) (b : Grid) (hz : |center Q t b| ≤ 2) (w h : ℝ) :
    (F (params J L hj he Q u hu t b hz) 0 0 w h:ℂ) = profile J L Q u t b w h := by
  change (raw _ first jacobian 0 0 w h:ℂ) = _
  by_cases hw : 0 < w
  · let z := offset (center Q t b) h
    have hx : exp (log w+z) = w*exp z := by rw [exp_add,exp_log hw]
    have hy : exp (log w-z) = w*exp (-z) := by rw [sub_eq_add_neg,exp_add,exp_log hw]
    have hxy : exp ((log w+z)/2) * exp ((log w-z)/2) = w := by
      rw [← exp_add,show (log w+z)/2+(log w-z)/2 = log w by ring, exp_log hw]
    have hm := pm b
    have hn := pn b
    have cx : Dyadic.cut b.1 (Angular.X (M b) w z) = Dyadic.bump (w*exp z) := by
      rw [Dyadic.cut, Angular.X, mul_assoc, show Dyadic.scale b.1 = M b from rfl,
        mul_div_cancel_left₀ _ hm.ne']
    have cy : Dyadic.cut b.2 (Angular.Y (N b) w z) = Dyadic.bump (w*exp (-z)) := by
      rw [Dyadic.cut, Angular.Y, mul_assoc, show Dyadic.scale b.2 = N b from rfl,
        mul_div_cancel_left₀ _ hn.ne']
    have hp : 0 < (u:ℝ)*Angular.X (M b) w z := by unfold Angular.X; positivity
    have hp' : 0 < Angular.Y (N b) w z := by unfold Angular.Y; positivity
    simp only [raw,if_pos hw,axis_zero,params,profile,amp,Angular.amp,Dyadic.box,first]
    rw [hx,hy,cx,cy,Kernel.vr_eq J hp,Kernel.vr_eq L hp',Angular.X,Angular.Y]
    rw [← Complex.ofReal_mul,← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    rw [show (u:ℝ)*M b * (w * exp z) = u*(M b*w*exp z) by ring,
      show N b * (w * exp (-z)) = N b*w*exp (-z) by ring]
    field_simp
    -- Join the two half-Jacobians before cancelling w.
    linear_combination (norm := ring) jacobian h * Dyadic.bump (w * exp z) *
      Dyadic.bump (w * exp (-z)) * SmoothMellin.weight J (u*(M b*w*exp z)) *
      SmoothMellin.weight L (N b*w*exp (-z)) * hxy
  · rw [raw,if_neg hw,profile,amp_zero _ _ _ _ _ (le_of_not_gt hw),mul_zero, Complex.ofReal_zero]

end Profile

/-- The constants for the transformed profile work in every order
simultaneously and allow the center to vary over the full interval. -/
theorem profile_jets (H : MellinBounds.Inputs) :
    ∃ D : ℕ → ℕ → ℝ, ∃ R : ℝ, 1 ≤ R ∧ ∀ J L : Instance, 4 ≤ K J → K J = K L →
      ∀ Q u : ℕ, 0 < u → ∀ t : Triple, ∀ b : Grid, |center Q t b| ≤ 2 →
      ∃ f : ℕ → ℕ → ℝ → ℝ → ℂ, f 0 0 = profile J L Q u t b ∧
      (∀ i j, Continuous (Function.uncurry (f i j))) ∧
      (∀ i j w h, f i j w h ≠ 0 → (1/2:ℝ) ≤ w ∧ w ≤ 2 ∧ |h| ≤ R) ∧
      (∀ i j w h, HasDerivAt (fun x => f i j x h) (f (i+1) j w h) w) ∧
      (∀ i j w h, HasDerivAt (f i j w) (f i (j+1) w h) h) ∧
      (∀ i j w h, ‖f i j w h‖ ≤ D i j) := by
  refine ⟨fun i j => (Profile.controlled H i j).bound.choose, Profile.radius,
    Profile.radius_ge, ?_⟩
  intro J L hj he Q u hu t b hz
  let P := Profile.params J L hj he Q u hu t b hz
  refine ⟨fun i j w h => (Profile.F P i j w h:ℂ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact funext fun w => funext fun h => Profile.formula J L hj he Q u hu t b hz w h
  · exact fun i j => Complex.continuous_ofReal.comp ((Profile.controlled H i j).cont P)
  · intro i j w h hx
    exact (Profile.controlled H i j).supp P w h (Complex.ofReal_ne_zero.mp hx)
  · exact fun i j w h => (Profile.first_w H P i j w h).ofReal_comp
  · exact fun i j w h => (Profile.first_h H P i j w h).ofReal_comp
  · intro i j w h
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (Profile.controlled H i j).bound.choose_spec P w h

end QuadraticTwists.SaddleGeometry
