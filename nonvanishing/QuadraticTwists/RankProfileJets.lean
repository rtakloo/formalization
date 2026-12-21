import QuadraticTwists.RankSaddleGeometry
import QuadraticTwists.RankWindowJets
import QuadraticTwists.Profile

/-! # Uniform mixed derivatives of the differentiated profile, §21.1

After the hyperbolic substitution the differentiated profile is again a
product of one-variable jets, and all of its mixed derivatives are
bounded by one array of constants.  The constants of the differentiated
weight depend on the order and on the logarithmic size of the box, so
the parameters carry the jet bounds themselves; the bounds are then
uniform over all candidates whose boxes have bounded logarithmic size.
-/
noncomputable section
namespace QuadraticTwists.SaddleGeometry.Rank
open Real Arithmetic Arithmetic.Sieve DoublePoisson SaddleSum SaddleGeometry
open SaddleGeometry.Profile (radius radius_ge support Fn lower raise Good gd gl js gr first start)
open Frequency.Rank.Amp (axis axis_zero axis_diff axis_supp axis_cont axis_bound)
open Arithmetic.RankKernel (V)
open Arithmetic.SmoothMellin (E)
open Arithmetic.Joint.LogTilt.RankProfile (T)
open Set Filter Topology
open scoped ContDiff

namespace Profile

/-- The data of one differentiated candidate box, together with the jet
bounds of its two weights. -/
structure Params (A : ℝ) (Cj Cl : ℕ → ℝ) where
  J : Instance
  j : ℕ
  l : ℕ
  a : ℝ
  b : ℝ
  z : ℝ
  pa : 0 < a
  pb : 0 < b
  hz : |z| ≤ 2
  hT : 1 ≤ T J
  ja : ∀ (d : ℕ) (y : ℝ), 0 < y → |E^[d] (V J j) y| ≤ Cj d * Real.exp (|Real.log y| / T J)
  jb : ∀ (d : ℕ) (y : ℝ), 0 < y → |E^[d] (V J l) y| ≤ Cl d * Real.exp (|Real.log y| / T J)
  la : |Real.log a| ≤ A * T J
  lb : |Real.log b| ≤ A * T J

variable {A : ℝ} {Cj Cl : ℕ → ℝ}

def raw (P : Params A Cj Cl) (c d : Fn) (m n : ℕ) (w h : ℝ) : ℝ :=
  if 0 < w then c w * d h * axis P.J P.j P.a m (log w + offset P.z h) *
    axis P.J P.l P.b n (log w - offset P.z h) else 0

def row (P : Params A Cj Cl) : ℕ → Fn → Fn → ℕ → ℕ → ℝ → ℝ → ℝ
  | 0,c,d,m,n => raw P c d m n
  | j+1,c,d,m,n => fun w h =>
    row P j c (deriv d) m n w h + row P j c (raise d) (m+1) n w h -
      row P j c (raise d) m (n+1) w h

def family (P : Params A Cj Cl) : ℕ → ℕ → Fn → Fn → ℕ → ℕ → ℝ → ℝ → ℝ
  | 0,j,c,d,m,n => row P j c d m n
  | i+1,j,c,d,m,n => fun w h =>
    family P i j (deriv c) d m n w h + family P i j (lower c) d (m+1) n w h +
      family P i j (lower c) d m (n+1) w h

variable {c d : Fn} {w h : ℝ}

theorem raw_w (P : Params A Cj Cl) (hc : Good c) (d : Fn) (m n : ℕ) (hw : 0 < w) (h : ℝ) :
    HasDerivAt (fun x => raw P c d m n x h)
      (raw P (deriv c) d m n w h + raw P (lower c) d (m+1) n w h +
        raw P (lower c) d m (n+1) w h) w := by
  have hw' := Real.hasDerivAt_log hw.ne'
  have hx := (axis_diff P.J P.hT P.j P.pa m _).comp w (hw'.add_const (offset P.z h))
  have hy := (axis_diff P.J P.hT P.l P.pb n _).comp w (hw'.sub_const (offset P.z h))
  have h₁ := ((hc w hw).differentiableAt (by simp)).hasDerivAt
  have h₂ := (((h₁.mul_const (d h)).mul hx).mul hy)
  simp only [raw,if_pos hw,lower]
  refine (HasDerivAt.congr_of_eventuallyEq ?_ (f := fun x => c x * d h *
    axis P.J P.j P.a m (log x + offset P.z h) *
    axis P.J P.l P.b n (log x - offset P.z h)) ?_)
  · convert h₂ using 1
    simp only [Function.comp_apply]
    ring
  · filter_upwards [eventually_gt_nhds hw] with x hx'
    rw [if_pos hx']

theorem raw_h (P : Params A Cj Cl) (c : Fn) (hd : ContDiff ℝ ∞ d) (m n : ℕ) (hw : 0 < w)
    (h : ℝ) :
    HasDerivAt (raw P c d m n w) (raw P c (deriv d) m n w h +
      raw P c (raise d) (m+1) n w h - raw P c (raise d) m (n+1) w h) h := by
  have hh := offset_derivative P.z h
  have hx := (axis_diff P.J P.hT P.j P.pa m _).comp h (hh.const_add (log w))
  have hy := (axis_diff P.J P.hT P.l P.pb n _).comp h (hh.const_sub (log w))
  have h₁ := (hd.differentiable (by simp) h).hasDerivAt
  have h₂ := (((h₁.const_mul (c w)).mul hx).mul hy)
  unfold raw raise
  simp only [if_pos hw]
  convert h₂ using 1
  simp only [Function.comp_apply]
  ring

theorem row_w (P : Params A Cj Cl) (hc : Good c) (d : Fn) (m n j : ℕ) (hw : 0 < w) (h : ℝ) :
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

theorem row_h (P : Params A Cj Cl) (c : Fn) (hd : ContDiff ℝ ∞ d) (m n j : ℕ) (hw : 0 < w)
    (h : ℝ) : HasDerivAt (row P j c d m n w) (row P (j+1) c d m n w h) h := by
  induction j generalizing d m n with
  | zero => exact raw_h P c hd m n hw h
  | succ j ih =>
    exact ((ih (contDiff_infty_iff_deriv.mp hd).2 m n).add (ih (gr hd) (m+1) n)).sub
      (ih (gr hd) m (n+1))

theorem family_w (P : Params A Cj Cl) (hc : Good c) (d : Fn) (m n i j : ℕ) (hw : 0 < w)
    (h : ℝ) :
    HasDerivAt (fun x => family P i j c d m n x h) (family P (i+1) j c d m n w h) w := by
  induction i generalizing c m n with
  | zero => exact row_w P hc d m n j hw h
  | succ i ih =>
    exact ((ih (gd hc) m n).add (ih (gl hc) (m+1) n)).add (ih (gl hc) m (n+1))

theorem family_h (P : Params A Cj Cl) (c : Fn) (hd : ContDiff ℝ ∞ d) (m n i j : ℕ)
    (hw : 0 < w) (h : ℝ) :
    HasDerivAt (family P i j c d m n w) (family P i (j+1) c d m n w h) h := by
  induction i generalizing c m n with
  | zero => exact row_h P c hd m n j hw h
  | succ i ih =>
    exact ((ih (deriv c) m n).add (ih (lower c) (m+1) n)).add (ih (lower c) m (n+1))

structure Controlled (F : Params A Cj Cl → ℝ → ℝ → ℝ) : Prop where
  supp : ∀ P w h, F P w h ≠ 0 → 1/2 ≤ w ∧ w ≤ 2 ∧ |h| ≤ radius
  cont : ∀ P, Continuous (Function.uncurry (F P))
  bound : ∃ C : ℝ, ∀ P w h, |F P w h| ≤ C

theorem add {F G : Params A Cj Cl → ℝ → ℝ → ℝ} (hf : Controlled F) (hg : Controlled G) :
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

theorem sub {F G : Params A Cj Cl → ℝ → ℝ → ℝ} (hf : Controlled F) (hg : Controlled G) :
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

theorem raw_supp (P : Params A Cj Cl) (m n : ℕ) (hn : raw P c d m n w h ≠ 0) :
    1/2 ≤ w ∧ w ≤ 2 ∧ |h| ≤ radius := by
  by_cases hw : 0 < w
  · rw [raw,if_pos hw] at hn
    exact support P.hz hw
      (axis_supp _ P.hT _ P.pa _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul hn)))
      (axis_supp _ P.hT _ P.pb _ _ (right_ne_zero_of_mul hn))
  exact (hn (if_neg hw)).elim

theorem raw_cont (P : Params A Cj Cl) (hc : Good c) (hd : ContDiff ℝ ∞ d) (m n : ℕ) :
    Continuous (Function.uncurry (raw P c d m n)) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases hw : 0 < p.1
  · have ho : Continuous (fun p : ℝ × ℝ => offset P.z p.2) := by
      unfold offset
      exact continuous_const.add (continuous_const.mul (Real.continuous_arsinh.comp
        (continuous_snd.div_const _)))
    have hl : ContinuousAt (fun p : ℝ × ℝ => log p.1) p :=
      continuous_fst.continuousAt.log hw.ne'
    have hx := (axis_cont P.J P.hT P.j P.pa m).continuousAt.comp (x:=p)
      (hl.add ho.continuousAt)
    have hy := (axis_cont P.J P.hT P.l P.pb n).continuousAt.comp (x:=p)
      (hl.sub ho.continuousAt)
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

theorem raw_control (hj : ∀ n, 0 ≤ Cj n) (hl : ∀ n, 0 ≤ Cl n)
    (hc : Good c) (hd : ContDiff ℝ ∞ d) (m n : ℕ) :
    Controlled (fun P : Params A Cj Cl => raw P c d m n) := by
  refine ⟨fun P _ _ => raw_supp P m n, fun P => raw_cont P hc hd m n,?_⟩
  have hs : ContinuousOn c (Icc (1/2) 2) :=
    fun x hx => (hc x ((by norm_num : (0:ℝ)<1/2).trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨C,h₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hs
  obtain ⟨D,h₂⟩ := (isCompact_Icc (a := -radius) (b := radius)).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  obtain ⟨Cut,hcut⟩ := Frequency.Amplitude.cutoff_bounds
  have hcut0 : ∀ n, 0 ≤ Cut n := fun n => (abs_nonneg _).trans (hcut n 0)
  let Zj := Frequency.Amplitude.combine Cut (fun n => Cj n * Real.exp (A + Real.log 2))
  let Zl := Frequency.Amplitude.combine Cut (fun n => Cl n * Real.exp (A + Real.log 2))
  refine ⟨max 0 (C*D*Zj m*Zl n),?_⟩
  intro P w h
  by_cases hh : raw P c d m n w h = 0
  · rw [hh,abs_zero]
    exact le_max_left _ _
  obtain ⟨h₀,h₃,h₄⟩ := raw_supp P m n hh
  have hw : 0 < w := by linarith
  have hw' : |c w| ≤ C := by simpa only [Real.norm_eq_abs] using h₁ w ⟨h₀,h₃⟩
  have hh' : |d h| ≤ D := by simpa only [Real.norm_eq_abs] using h₂ h (abs_le.mp h₄)
  have hp := mul_le_mul hw' hh' (abs_nonneg _) ((abs_nonneg _).trans hw')
  have hbx := axis_bound P.J P.hT P.j P.pa P.la P.ja hj hcut hcut0 m
    (log w+offset P.z h)
  have hby := axis_bound P.J P.hT P.l P.pb P.lb P.jb hl hcut hcut0 n
    (log w-offset P.z h)
  have hq := mul_le_mul hp hbx (abs_nonneg _) ((by positivity : 0 ≤ |c w| * |d h|).trans hp)
  rw [raw,if_pos hw,abs_mul,abs_mul,abs_mul]
  exact (mul_le_mul hq hby (abs_nonneg _)
    ((by positivity : 0 ≤ |c w| * |d h| *
      |axis P.J P.j P.a m (log w + offset P.z h)|).trans hq)).trans (le_max_right _ _)

theorem control (hjn : ∀ n, 0 ≤ Cj n) (hln : ∀ n, 0 ≤ Cl n)
    (hc : Good c) (hd : ContDiff ℝ ∞ d) (m n i j : ℕ) :
    Controlled (fun P : Params A Cj Cl => family P i j c d m n) := by
  induction i generalizing c m n with
  | zero =>
    simp only [family]
    induction j generalizing d m n with
    | zero => exact raw_control hjn hln hc hd m n
    | succ j ih =>
      exact sub (add (ih (contDiff_infty_iff_deriv.mp hd).2 m n) (ih (gr hd) (m+1) n))
        (ih (gr hd) m (n+1))
  | succ i ih =>
    exact add (add (ih (gd hc) m n) (ih (gl hc) (m+1) n)) (ih (gl hc) m (n+1))

def F (P : Params A Cj Cl) (i j : ℕ) (w h : ℝ) := family P i j first jacobian 0 0 w h

theorem controlled (hjn : ∀ n, 0 ≤ Cj n) (hln : ∀ n, 0 ≤ Cl n) (i j : ℕ) :
    Controlled (fun P : Params A Cj Cl => F P i j) := control hjn hln start js 0 0 i j

theorem first_w (hjn : ∀ n, 0 ≤ Cj n) (hln : ∀ n, 0 ≤ Cl n) (P : Params A Cj Cl)
    (i j : ℕ) (w h : ℝ) : HasDerivAt (fun x => F P i j x h) (F P (i+1) j w h) w := by
  by_cases hw : 0 < w
  · exact family_w P start jacobian _ _ _ _ hw h
  have hs : w < 1/2 := by linarith
  have he : F P (i+1) j w h = 0 := by_contra fun hh =>
    not_le.mpr hs ((controlled hjn hln (i+1) j).supp P w h hh).1
  rw [he]
  apply (hasDerivAt_const w (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds hs] with x hx
  exact by_contra fun hh => not_le.mpr hx ((controlled hjn hln i j).supp P x h hh).1

theorem first_h (hjn : ∀ n, 0 ≤ Cj n) (hln : ∀ n, 0 ≤ Cl n) (P : Params A Cj Cl)
    (i j : ℕ) (w h : ℝ) : HasDerivAt (F P i j w) (F P i (j+1) w h) h := by
  by_cases hw : 0 < w
  · exact family_h P first js _ _ _ _ hw h
  have hs : w < 1/2 := by linarith
  have he : F P i (j+1) w h = 0 := by_contra fun hh =>
    not_le.mpr hs ((controlled hjn hln i (j+1)).supp P w h hh).1
  rw [he]
  apply (hasDerivAt_const h (0:ℝ)).congr_of_eventuallyEq
  exact Eventually.of_forall fun x => by_contra fun hh =>
    not_le.mpr hs ((controlled hjn hln i j).supp P w x hh).1

def params {A : ℝ} {Cj Cl : ℕ → ℝ} (J : Instance) (hT : 1 ≤ T J) (j l : ℕ)
    (hj : ∀ (d : ℕ) (y : ℝ), 0 < y → |E^[d] (V J j) y| ≤ Cj d * Real.exp (|Real.log y| / T J))
    (hl : ∀ (d : ℕ) (y : ℝ), 0 < y → |E^[d] (V J l) y| ≤ Cl d * Real.exp (|Real.log y| / T J))
    (Q u : ℕ) (hu : 0 < u) (t : Triple) (b : Grid) (hz : |center Q t b| ≤ 2)
    (ha : |Real.log ((u:ℝ) * M b)| ≤ A * T J) (hb : |Real.log (N b)| ≤ A * T J) :
    Params A Cj Cl :=
  ⟨J,j,l,u*M b,N b,center Q t b,mul_pos (Nat.cast_pos.mpr hu) (pm b),pn b,hz,hT,hj,hl,ha,hb⟩

theorem amp_zero (J : Instance) (j l u : ℕ) (b : Grid) {w : ℝ} (z : ℝ) (hw : w ≤ 0) :
    amp J j l u b w z = 0 := by
  have hs : Dyadic.cut b.1 (Angular.X (M b) w z) = 0 := by_contra fun hh =>
    not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (pm b).le hw) (exp_pos z).le)
      ((half_pos (pm b)).trans (Dyadic.cut_support hh).1)
  simp [amp,Angular.Rank.amp,Dyadic.box,hs]

theorem formula {A : ℝ} {Cj Cl : ℕ → ℝ} (J : Instance) (hT : 1 ≤ T J) (j l : ℕ)
    (hj : ∀ (d : ℕ) (y : ℝ), 0 < y → |E^[d] (V J j) y| ≤ Cj d * Real.exp (|Real.log y| / T J))
    (hl : ∀ (d : ℕ) (y : ℝ), 0 < y → |E^[d] (V J l) y| ≤ Cl d * Real.exp (|Real.log y| / T J))
    (Q u : ℕ) (hu : 0 < u) (t : Triple) (b : Grid) (hz : |center Q t b| ≤ 2)
    (ha : |Real.log ((u:ℝ) * M b)| ≤ A * T J) (hb : |Real.log (N b)| ≤ A * T J)
    (w h : ℝ) :
    (F (params J hT j l hj hl Q u hu t b hz ha hb) 0 0 w h:ℂ) =
      profile J j l Q u t b w h := by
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
    simp only [raw,if_pos hw,axis_zero,params,profile,amp,Angular.Rank.amp,Dyadic.box,first]
    rw [hx,hy,cx,cy,Angular.X,Angular.Y]
    rw [← Complex.ofReal_mul,← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    rw [show (u:ℝ)*M b * (w * exp z) = u*(M b*w*exp z) by ring,
      show N b * (w * exp (-z)) = N b*w*exp (-z) by ring]
    field_simp
    linear_combination (norm := ring) jacobian h * Dyadic.bump (w * exp z) *
      Dyadic.bump (w * exp (-z)) * V J j (u*(M b*w*exp z)) *
      V J l (N b*w*exp (-z)) * hxy
  · rw [raw,if_neg hw,profile,amp_zero _ _ _ _ _ _ (le_of_not_gt hw),mul_zero,
      Complex.ofReal_zero]

end Profile

/-- **The constants for the transformed differentiated profile work in
every order simultaneously.** -/
theorem profile_jets (st : DiffTrace.StirlingRatio) (hgs : DiffTrace.GaussianShift)
    (j l : ℕ) (A : ℝ) :
    ∃ (D : ℕ → ℕ → ℝ) (R K₀ : ℝ), 1 ≤ R ∧ ∀ J : Instance, K₀ ≤ K J → 1 ≤ T J →
      T J = Real.log (K J * (J.D.q:ℝ)) → 2 ≤ Arithmetic.MellinBounds.ell J →
      ∀ Q u : ℕ, 0 < u → ∀ t : Triple, ∀ b : Grid, |center Q t b| ≤ 2 →
      |Real.log ((u:ℝ) * M b)| ≤ A * T J → |Real.log (N b)| ≤ A * T J →
      ∃ f : ℕ → ℕ → ℝ → ℝ → ℂ, f 0 0 = profile J j l Q u t b ∧
      (∀ i k, Continuous (Function.uncurry (f i k))) ∧
      (∀ i k w h, f i k w h ≠ 0 → (1/2:ℝ) ≤ w ∧ w ≤ 2 ∧ |h| ≤ R) ∧
      (∀ i k w h, HasDerivAt (fun x => f i k x h) (f (i+1) k w h) w) ∧
      (∀ i k w h, HasDerivAt (f i k w) (f i (k+1) w h) h) ∧
      (∀ i k w h, ‖f i k w h‖ ≤ D i k) := by
  obtain ⟨Cj,Kj,hCj,hjets⟩ := DiffTrace.RankWeight.V_jets st hgs j
  obtain ⟨Cl,Kl,hCl,hljets⟩ := DiffTrace.RankWeight.V_jets st hgs l
  refine ⟨fun i k => (Profile.controlled (A := A) hCj hCl i k).bound.choose,
    radius,max Kj Kl,radius_ge,?_⟩
  intro J hk hT hTe hell Q u hu t b hz ha hb
  obtain ⟨hkj,hkl⟩ := max_le_iff.mp hk
  have hj := hjets J hkj hT hTe hell
  have hl := hljets J hkl hT hTe hell
  let P := Profile.params J hT j l hj hl Q u hu t b hz ha hb
  refine ⟨fun i k w h => (Profile.F P i k w h:ℂ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact funext fun w => funext fun h =>
      Profile.formula J hT j l hj hl Q u hu t b hz ha hb w h
  · exact fun i k => Complex.continuous_ofReal.comp ((Profile.controlled hCj hCl i k).cont P)
  · intro i k w h hx
    exact (Profile.controlled hCj hCl i k).supp P w h (Complex.ofReal_ne_zero.mp hx)
  · exact fun i k w h => (Profile.first_w hCj hCl P i k w h).ofReal_comp
  · exact fun i k w h => (Profile.first_h hCj hCl P i k w h).ofReal_comp
  · intro i k w h
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (Profile.controlled hCj hCl i k).bound.choose_spec P w h

end QuadraticTwists.SaddleGeometry.Rank
