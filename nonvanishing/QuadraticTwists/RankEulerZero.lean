import QuadraticTwists.EulerZero
import QuadraticTwists.RankKernel

/-!
# Summing the zero frequency of the §21.1 diagonal

The zero frequency of the dual sum of the mixed trace is the integral of
`G J j k u v x = V_j(ux)(B_k(vx) − V_k(vx))/x`, and the diagonal carries
the same product over the integers prime to the conductor.  Here the two
are compared, exactly as in §5 for the first moment: the iterated
logarithmic derivatives of `G` are bounded through the two contour
shifts of the differentiated weight, so ordinary Euler–Maclaurin on each
residue class prime to the conductor applies.  The difference is at most
an arbitrary power of `v/K`, times the quotient `T_u/T_v = v/u` of the
two scales.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankEulerZero
open Sieve TraceError Set MeasureTheory Real Filter Topology
open Arithmetic.SmoothMellin Arithmetic.MellinBounds
open Arithmetic.EulerZero hiding T
open Arithmetic.Joint.LogTilt.RankProfile

/-- **The iterated logarithmic derivatives of a differentiated weight are
differentiable.**  Each is the real part of a vertical integral in the
logarithm. -/
theorem iter_diff (I : Instance) {T a : ℝ} (ht : 1 ≤ T) (ha : 1/T ≤ |a|)
    (hp : 0 < ell I + a) (c d : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (E^[d] (DiffTrace.weighted I T c a))
      (E^[d+1] (DiffTrace.weighted I T c a) x / x) x := by
  have he : E^[d] (DiffTrace.weighted I T c a) =ᶠ[𝓝 x]
      (fun y => (DiffTrace.vertical I T c a d (Real.log y)).re) :=
    (lt_mem_nhds hx).mono fun y hy => DiffTrace.iter_vertical I ht ha hp c d hy
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (Real.log x)
    (DiffTrace.vertical_diff I ht ha hp c d (Real.log x))
  have hh : HasDerivAt (fun y => (DiffTrace.vertical I T c a d (Real.log y)).re)
      ((DiffTrace.vertical I T c a (d+1) (Real.log x)).re * x⁻¹) x :=
    hd.comp x (Real.hasDerivAt_log hx.ne')
  have h2 := hh.congr_of_eventuallyEq he
  rwa [← DiffTrace.iter_vertical I ht ha hp c (d+1) hx,← div_eq_mul_inv] at h2

theorem line_two (J : Instance) (hT : 1 ≤ T J) : 1/T J ≤ |(2:ℝ)| := by
  rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),div_le_iff₀ (by linarith : (0:ℝ) < T J)]
  linarith

theorem line_one (J : Instance) (hT : 1 ≤ T J) : 1/T J ≤ |(-1:ℝ)| := by
  rw [abs_of_nonpos (by norm_num : (-1:ℝ) ≤ 0),neg_neg,
    div_le_one (by linarith : (0:ℝ) < T J)]
  exact hT

/-- The first factor: the iterates of the first weight. -/
def L (J : Instance) (j i : ℕ) := E^[i] (DiffTrace.weighted J (T J) j 2)

/-- The second factor: the iterates of the complement of the second
weight by its residue polynomial. -/
def R (J : Instance) (k i : ℕ) (x : ℝ) :=
  -(E^[i] (fun y => DiffTrace.weighted J (T J) k 2 y - DiffTrace.B J (T J) k y) x)

/-- **The complement is itself a weight on a negative line.** -/
theorem complement (hs : DiffTrace.GaussianShift) (J : Instance) (hT : 1 ≤ T J)
    (hell : 1 < ell J) (k : ℕ) :
    (fun y => DiffTrace.weighted J (T J) k 2 y - DiffTrace.B J (T J) k y)
      = DiffTrace.weighted J (T J) k (-1) := by
  have h := DiffTrace.move_line J hs (T J) k (a := -1) (by norm_num) (by linarith)
  rw [← h]
  funext y
  rw [if_pos (show (-1:ℝ) < 0 by norm_num)]

theorem L_step (hs : DiffTrace.GaussianShift) (J : Instance) (hT : 1 ≤ T J) (j i : ℕ)
    {u x : ℝ} (hu : 0 < u) (hx : 0 < x) :
    HasDerivAt (fun y => L J j i (u*y)) (L J j (i+1) (u*x)/x) x := by
  have h := (iter_diff J hT (line_two J hT) (by linarith [ell_pos J]) j i
    (mul_pos hu hx)).comp x ((hasDerivAt_id' x).const_mul u)
  convert h using 1
  unfold L
  field_simp
  ring

theorem R_step (hs : DiffTrace.GaussianShift) (J : Instance) (hT : 1 ≤ T J)
    (hell : 1 < ell J) (k i : ℕ) {v x : ℝ} (hv : 0 < v) (hx : 0 < x) :
    HasDerivAt (fun y => R J k i (v*y)) (R J k (i+1) (v*x)/x) x := by
  have h := ((iter_diff J hT (line_one J hT) (by linarith) k i
    (mul_pos hv hx)).comp x ((hasDerivAt_id' x).const_mul v)).neg
  convert h using 1
  · funext y
    rw [R,complement hs J hT hell k]
    rfl
  · rw [R,complement hs J hT hell k]
    field_simp
    ring

/-- The jets of the product, as in §5. -/
def jet (J : Instance) (j k : ℕ) (u v : ℝ) : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ
  | 0,i,c,l,x => (L J j i (u*x) * R J k c (v*x)) / x^(l+1)
  | n+1,i,c,l,x => jet J j k u v n (i+1) c (l+1) x + jet J j k u v n i (c+1) (l+1) x -
                      (l+1:ℝ)*jet J j k u v n i c (l+1) x

theorem jet_diff (hs : DiffTrace.GaussianShift) (J : Instance) (hT : 1 ≤ T J)
    (hell : 1 < ell J) (j k : ℕ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (n i c l : ℕ)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (jet J j k u v n i c l) (jet J j k u v (n+1) i c l x) x := by
  induction n generalizing i c l with
  | zero =>
    have h := ((L_step hs J hT j i hu hx).mul (R_step hs J hT hell k c hv hx)).div
      ((hasDerivAt_id' x).pow (l+1)) (pow_ne_zero _ hx.ne')
    simp only [jet]
    convert h using 1
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ]
    field_simp
    ring
  | succ n ih =>
    exact ((ih (i+1) c (l+1)).add (ih i (c+1) (l+1))).sub
      ((ih i c (l+1)).const_mul (l+1:ℝ))

/-- The scale of §5 for one divisor. -/
def S (J : Instance) (u : ℝ) := K J * J.D.q / u

theorem S_pos (J : Instance) {u : ℝ} (hu : 0 < u) : 0 < S J u := by
  have hK : 0 < K J := by linarith [weight_gt J]
  have hq : 0 < (J.D.q:ℝ) := by exact_mod_cast J.D.positive
  unfold S
  positivity

theorem scaled (J : Instance) {u x : ℝ} : K J * J.D.q / (u*x) = S J u / x := by
  rw [S,div_div]

def costL (c i : ℕ) := DiffTrace.cap c * (1+|upperAt i 1|+|upperAt i 2|)
def costR (c i d : ℕ) := DiffTrace.cap c * (1+|lowerAt i d|+|lowerAt i 1|)

theorem costL_nonneg (c i : ℕ) : 0 ≤ costL c i :=
  mul_nonneg (DiffTrace.cap_nonneg c) (by positivity)

theorem costR_nonneg (c i d : ℕ) : 0 ≤ costR c i d :=
  mul_nonneg (DiffTrace.cap_nonneg c) (by positivity)

/-- **The two factors.**  The first weight decays at infinity to two
orders, the complement vanishes at the origin to order `d` and grows at
most linearly in the scaled variable. -/
theorem LR (hs : DiffTrace.GaussianShift) (J : Instance) (hT : 1 ≤ T J) (j k d : ℕ)
    (hd : 1 ≤ d) (hk : 4*(d:ℝ) ≤ K J) {u v x : ℝ} (hu : 0 < u) (hv : 0 < v) (hx : 0 < x)
    (i : ℕ) :
    |L J j i (u*x)| ≤ costL j i * min (S J u/x) ((S J u/x)^2) ∧
    |R J k i (v*x)| ≤ costR k i d * min ((x/S J v)^d) (x/S J v) := by
  have hd' : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have he : 2*(d:ℝ) ≤ ell J := by rw [twice_ell] at hk; linarith
  have hell : (2:ℝ) ≤ ell J := by linarith
  have hu' := S_pos J hu
  have hv' := S_pos J hv
  have hq : 0 ≤ S J u / x := by positivity
  have hz : 0 ≤ x / S J v := by positivity
  constructor
  · rw [mul_min_of_nonneg _ _ (costL_nonneg j i)]
    refine le_min ?_ ?_
    · have h := DiffTrace.V_high J hs hT j i (m := 1) (by norm_num) (by push_cast; linarith)
        (mul_pos hu hx)
      rw [pow_one,scaled J,← mul_assoc] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ hq)
      unfold costL
      exact mul_le_mul_of_nonneg_left
        (by linarith [le_abs_self (upperAt i 1),abs_nonneg (upperAt i 2)])
        (DiffTrace.cap_nonneg j)
    · have h := DiffTrace.V_high J hs hT j i (m := 2) (by norm_num) (by push_cast; linarith)
        (mul_pos hu hx)
      rw [scaled J,← mul_assoc] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      unfold costL
      exact mul_le_mul_of_nonneg_left
        (by linarith [le_abs_self (upperAt i 2),abs_nonneg (upperAt i 1)])
        (DiffTrace.cap_nonneg j)
  · rw [R,abs_neg,mul_min_of_nonneg _ _ (costR_nonneg k i d)]
    refine le_min ?_ ?_
    · have h := DiffTrace.V_low J hs hT k i (m := d) (by linarith) he (mul_pos hv hx)
      rw [show v*x/(K J * J.D.q) = x / S J v by rw [S,div_div_eq_mul_div,mul_comm x],
        ← mul_assoc] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hz d))
      unfold costR
      exact mul_le_mul_of_nonneg_left
        (by linarith [le_abs_self (lowerAt i d),abs_nonneg (lowerAt i 1)])
        (DiffTrace.cap_nonneg k)
    · have h := DiffTrace.V_low J hs hT k i (m := 1) (by norm_num) (by push_cast; linarith)
        (mul_pos hv hx)
      rw [pow_one,show v*x/(K J * J.D.q) = x / S J v by rw [S,div_div_eq_mul_div,mul_comm x],
        ← mul_assoc] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ hz)
      unfold costR
      exact mul_le_mul_of_nonneg_left
        (by linarith [le_abs_self (lowerAt i 1),abs_nonneg (lowerAt i d)])
        (DiffTrace.cap_nonneg k)

/-- The majorant of the jets. -/
def major (J : Instance) (u v : ℝ) (d n : ℕ) (x : ℝ) :=
  min (S J u/x) ((S J u/x)^2) * min ((x/S J v)^d) (x/S J v) / x^(n+1)

theorem minA_nonneg (J : Instance) {u x : ℝ} (hu : 0 < u) (hx : 0 < x) :
    0 ≤ min (S J u/x) ((S J u/x)^2) :=
  le_min (div_nonneg (S_pos J hu).le hx.le) (sq_nonneg _)

theorem minB_nonneg (J : Instance) {v x : ℝ} (hv : 0 < v) (hx : 0 < x) (d : ℕ) :
    0 ≤ min ((x/S J v)^d) (x/S J v) :=
  le_min (pow_nonneg (div_nonneg hx.le (S_pos J hv).le) d)
    (div_nonneg hx.le (S_pos J hv).le)

theorem major_nonneg (J : Instance) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (d n : ℕ)
    {x : ℝ} (hx : 0 < x) : 0 ≤ major J u v d n x :=
  div_nonneg (mul_nonneg (minA_nonneg J hu hx) (minB_nonneg J hv hx d))
    (pow_nonneg hx.le _)

/-- **The jets are bounded by the majorant.** -/
theorem jet_bound (hs : DiffTrace.GaussianShift) (j k n i c l d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : Instance, 1 ≤ T J → 4*(d:ℝ) ≤ K J → ∀ u v : ℝ, 0 < u → 0 < v →
      ∀ x : ℝ, 0 < x → |jet J j k u v n i c l x| ≤ C * major J u v d (n+l) x := by
  induction n generalizing i c l with
  | zero =>
    refine ⟨costL j i * costR k c d + 1,
      by linarith [mul_nonneg (costL_nonneg j i) (costR_nonneg k c d)],?_⟩
    intro J hT hk u v hu hv x hx
    obtain ⟨ha,_⟩ := LR hs J hT j k d hd hk hu hv hx i
    obtain ⟨_,hb⟩ := LR hs J hT j k d hd hk hu hv hx c
    have key : |L J j i (u*x)| * |R J k c (v*x)| ≤
        (costL j i * costR k c d + 1) * (min (S J u/x) ((S J u/x)^2) *
          min ((x/S J v)^d) (x/S J v)) := by
      have h := mul_le_mul ha hb (abs_nonneg _)
        (mul_nonneg (costL_nonneg j i) (minA_nonneg J hu hx))
      refine h.trans ?_
      rw [show costL j i * min (S J u/x) ((S J u/x)^2) *
          (costR k c d * min ((x/S J v)^d) (x/S J v))
        = (costL j i * costR k c d) * (min (S J u/x) ((S J u/x)^2) *
          min ((x/S J v)^d) (x/S J v)) by ring]
      exact mul_le_mul_of_nonneg_right (by linarith)
        (mul_nonneg (minA_nonneg J hu hx) (minB_nonneg J hv hx d))
    rw [jet,abs_div,abs_mul,abs_of_pos (pow_pos hx (l+1)),Nat.zero_add,major]
    calc |L J j i (u*x)| * |R J k c (v*x)| / x^(l+1)
        ≤ ((costL j i * costR k c d + 1) * (min (S J u/x) ((S J u/x)^2) *
            min ((x/S J v)^d) (x/S J v))) / x^(l+1) :=
          div_le_div_of_nonneg_right key (pow_pos hx (l+1)).le
      _ = _ := by ring
  | succ n ih =>
    obtain ⟨A,hA,a⟩ := ih (i+1) c (l+1)
    obtain ⟨B,hB,b⟩ := ih i (c+1) (l+1)
    obtain ⟨D,hD,e⟩ := ih i c (l+1)
    refine ⟨A+B+(l+1:ℝ)*D,by positivity,?_⟩
    intro J hT hk u v hu hv x hx
    rw [jet,show n+1+l = n+(l+1) by omega,add_mul (A+B),add_mul A B,mul_assoc ((l:ℝ)+1)]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos (show 0 < (l+1:ℝ) by positivity)]
    exact add_le_add ((abs_add_le _ _).trans
      (add_le_add (a J hT hk u v hu hv x hx) (b J hT hk u v hu hv x hx)))
        (mul_le_mul_of_nonneg_left (e J hT hk u v hu hv x hx) (by positivity))

theorem major_zero (J : Instance) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (j n : ℕ) (hn : n ≤ j)
    {x : ℝ} (hx : 0 < x) :
    major J u v (j+2) n x ≤ S J u * x^(j-n) / (S J v)^(j+2) := by
  have hu' := S_pos J hu
  have hv' := S_pos J hv
  have heq : S J u/x * ((x/S J v)^(j+2)) / x^(n+1) = S J u * x^(j-n) / (S J v)^(j+2) := by
    rw [div_pow,show j+2 = (j-n)+(n+1)+1 by omega,pow_add,pow_add]
    field_simp
    ring
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul (min_le_left _ _)
    (min_le_left _ _) (minB_nonneg J hv hx _) (div_nonneg hu'.le hx.le))
    (pow_pos hx (n+1)).le) (le_of_eq heq)

theorem major_top (J : Instance) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (d n : ℕ)
    {x : ℝ} (hx : 0 < x) :
    major J u v d n x ≤ (S J u/S J v)/x^(n+1) ∧
    major J u v d n x ≤ (S J u^2/S J v)/x^(n+2) := by
  have hu' := S_pos J hu
  have hv' := S_pos J hv
  constructor
  · have heq : S J u/x * (x/S J v) / x^(n+1) = (S J u/S J v)/x^(n+1) := by
      field_simp
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul (min_le_left _ _)
      (min_le_right _ _) (minB_nonneg J hv hx d) (div_nonneg hu'.le hx.le))
      (pow_pos hx (n+1)).le) (le_of_eq heq)
  · have heq : (S J u/x)^2 * (x/S J v) / x^(n+1) = (S J u^2/S J v)/x^(n+2) := by
      rw [div_pow,pow_succ x (n+1)]
      field_simp
      ring
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul (min_le_right _ _)
      (min_le_right _ _) (minB_nonneg J hv hx d) (sq_nonneg _))
      (pow_pos hx (n+1)).le) (le_of_eq heq)

/-- **The jets vanish at both ends.**  `N` is the order of
differentiation of §5, independent of the two orders of the
statistics. -/
theorem edge (hs : DiffTrace.GaussianShift) (J : Instance) (hT : 1 ≤ T J) (j k N : ℕ)
    (hk : 4*((N+2:ℕ):ℝ) ≤ K J) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (n : ℕ) (hn : n < N) :
    Vanish (jet J j k u v n 0 0 0) := by
  obtain ⟨C,hc,h⟩ := jet_bound hs j k n 0 0 0 (N+2) (by omega)
  have hu' := S_pos J hu
  have hv' := S_pos J hv
  have hkk : 4*((N+2:ℕ):ℝ) ≤ K J := hk
  constructor
  · refine ⟨C * S J u/(S J v)^(N+2),?_⟩
    intro x hx hx1
    calc |jet J j k u v n 0 0 0 x|
        ≤ C * (S J u * x^(N-n) / (S J v)^(N+2)) :=
          (h J hT hkk u v hu hv x hx).trans (mul_le_mul_of_nonneg_left
            (major_zero J hu hv N n hn.le hx) hc.le)
      _ = (C * S J u/(S J v)^(N+2)) * x^(N-n) := by ring
      _ ≤ (C * S J u/(S J v)^(N+2)) * x :=
          mul_le_mul_of_nonneg_left (pow_le_of_le_one hx.le hx1 (by omega))
            (div_nonneg (mul_nonneg hc.le hu'.le) (pow_nonneg hv'.le _))
  · refine ⟨C * (S J u^2/S J v),?_⟩
    intro x hx
    have hx0 : (0:ℝ) < x := zero_lt_one.trans_le hx
    calc |jet J j k u v n 0 0 0 x|
        ≤ C * ((S J u^2/S J v)/x^(n+2)) :=
          (h J hT hkk u v hu hv x hx0).trans (mul_le_mul_of_nonneg_left
            (major_top J hu hv (N+2) n hx0).2 hc.le)
      _ = (C * (S J u^2/S J v))/x^(n+2) := by ring
      _ ≤ (C * (S J u^2/S J v))/x^2 :=
          div_le_div_of_nonneg_left (mul_nonneg hc.le (div_nonneg (sq_nonneg _) hv'.le))
            (pow_pos hx0 2) (pow_le_pow_right₀ hx (by omega))

/-- The ladder of iterated derivatives of the integrand. -/
def ladder (J : Instance) (j k : ℕ) (u v : ℝ) (n : ℕ) : ℝ → ℝ := jet J j k u v n 0 0 0

theorem ladder_zero (J : Instance) (j k : ℕ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    {x : ℝ} (hx : 0 ≤ x) : ladder J j k u v 0 x = RankKernel.G J j k u v x := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simp [ladder,jet,RankKernel.G]
  · simp only [ladder,jet,L,R,RankKernel.G,RankKernel.V,Function.iterate_zero_apply,pow_one]
    ring

theorem derivative (hs : DiffTrace.GaussianShift) (J : Instance) (hT : 1 ≤ T J)
    (hell : 1 < ell J) (j k : ℕ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (n : ℕ)
    {x : ℝ} (hx : 0 < x) :
    deriv^[n] (RankKernel.G J j k u v) x = ladder J j k u v n x := by
  induction n generalizing x with
  | zero => exact (ladder_zero J j k hu hv hx.le).symm
  | succ n ih =>
    have he : deriv^[n] (RankKernel.G J j k u v) =ᶠ[𝓝 x] ladder J j k u v n :=
      (lt_mem_nhds hx).mono fun y hy => ih hy
    rw [Function.iterate_succ_apply',he.deriv_eq]
    exact (jet_diff hs J hT hell j k hu hv n 0 0 0 hx).deriv

theorem derivative_at (hs : DiffTrace.GaussianShift) (J : Instance) (hT : 1 ≤ T J)
    (hell : 1 < ell J) (j k : ℕ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (n : ℕ)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv^[n] (RankKernel.G J j k u v))
      (deriv^[n+1] (RankKernel.G J j k u v) x) x := by
  have he : deriv^[n] (RankKernel.G J j k u v) =ᶠ[𝓝 x] ladder J j k u v n :=
    (lt_mem_nhds hx).mono fun y hy => derivative hs J hT hell j k hu hv n hy
  rw [derivative hs J hT hell j k hu hv _ hx]
  exact (jet_diff hs J hT hell j k hu hv n 0 0 0 hx).congr_of_eventuallyEq he

/-- **The L¹ norm of the `N`-th derivative.** -/
theorem derivative_L1 (hs : DiffTrace.GaussianShift) (j k N : ℕ) (hN : 1 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : Instance, 1 ≤ T J → 1 < ell J → 4*((N+2:ℕ):ℝ) ≤ K J →
      ∀ u v : ℝ, 0 < u → 0 < v →
      IntegrableOn (jet J j k u v N 0 0 0) (Ioi 0) ∧
      (∫ x in Ioi (0:ℝ), |jet J j k u v N 0 0 0 x|) ≤ C * (S J u/S J v)/(S J v)^N := by
  obtain ⟨C,hc,h⟩ := jet_bound hs j k N 0 0 0 (N+2) (by omega)
  refine ⟨2*C,by positivity,?_⟩
  intro J hT hell hk u v hu hv
  have hu' := S_pos J hu
  have hv' := S_pos J hv
  have hcc : 0 < C * (S J u/S J v) := mul_pos hc (div_pos hu' hv')
  have fc : ContinuousOn (jet J j k u v N 0 0 0) (Ioi 0) :=
    fun x hx => (jet_diff hs J hT hell j k hu hv N 0 0 0 hx).continuousAt.continuousWithinAt
  have hres := l1_generic _ fc hN hcc hv' ?_ ?_
  · refine ⟨hres.1,hres.2.trans (le_of_eq ?_)⟩
    field_simp
    ring
  · intro x hx
    refine (h J hT hk u v hu hv x hx).trans ?_
    refine (mul_le_mul_of_nonneg_left (major_zero J hu hv N N le_rfl hx) hc.le).trans ?_
    rw [Nat.sub_self,pow_zero,mul_one]
    refine le_of_eq ?_
    have hne : S J v ≠ 0 := hv'.ne'
    field_simp
    ring
  · intro x hx
    refine (h J hT hk u v hu hv x hx).trans ?_
    refine (mul_le_mul_of_nonneg_left (major_top J hu hv (N+2) N hx).1 hc.le).trans ?_
    exact le_of_eq (by ring)

theorem bounds (hs : DiffTrace.GaussianShift) (j k N : ℕ) (hN : 1 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : Instance, 1 ≤ T J → 1 < ell J → 4*((N+2:ℕ):ℝ) ≤ K J →
      ∀ u v : ℝ, 0 < u → 0 < v →
      IntegrableOn (deriv^[N] (RankKernel.G J j k u v)) (Ioi 0) ∧
      (∫ x in Ioi (0:ℝ), |deriv^[N] (RankKernel.G J j k u v) x|)
        ≤ C * (S J u/S J v)/(S J v)^N := by
  obtain ⟨C,hc,hh⟩ := derivative_L1 hs j k N hN
  refine ⟨C,hc,?_⟩
  intro J hT hell hk u v hu hv
  obtain ⟨hi,he⟩ := hh J hT hell hk u v hu hv
  exact ⟨hi.congr_fun (fun x hx => (derivative hs J hT hell j k hu hv N hx).symm)
      measurableSet_Ioi,
    (setIntegral_congr_fun measurableSet_Ioi
      (fun x hx => congrArg abs (derivative hs J hT hell j k hu hv N hx))).trans_le he⟩

theorem vanishes (hs : DiffTrace.GaussianShift) (J : Instance) (hT : 1 ≤ T J)
    (hell : 1 < ell J) (j k N : ℕ) (hk : 4*((N+2:ℕ):ℝ) ≤ K J) {u v : ℝ} (hu : 0 < u)
    (hv : 0 < v) (n : ℕ) (hn : n < N) : Vanish (deriv^[n] (RankKernel.G J j k u v)) := by
  obtain ⟨⟨A,hA⟩,⟨B,hB⟩⟩ := edge hs J hT j k N hk hu hv n hn
  exact ⟨⟨A,fun x hx hx' =>
      (congrArg abs (derivative hs J hT hell j k hu hv n hx)).trans_le (hA x hx hx')⟩,
    ⟨B,fun x hx => (congrArg abs (derivative hs J hT hell j k hu hv n
      (zero_lt_one.trans_le hx))).trans_le (hB x hx)⟩⟩

open scoped Classical

theorem integrable (hs : DiffTrace.GaussianShift) (J : Instance) (hT : 1 ≤ T J)
    (hell : 1 < ell J) (j k N : ℕ) (hN : 1 ≤ N) (hk : 4*((N+2:ℕ):ℝ) ≤ K J)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (RankKernel.G J j k u v) (Ioi 0) := by
  apply vanish_integrable (vanishes hs J hT hell j k N hk hu hv 0 (by omega))
  exact fun x hx =>
    (derivative_at hs J hT hell j k hu hv 0 hx).continuousAt.continuousWithinAt

theorem summable (hs : DiffTrace.GaussianShift) (J : Instance) (hT : 1 ≤ T J)
    (hell : 1 < ell J) (j k N : ℕ) (hN : 1 ≤ N) (hk : 4*((N+2:ℕ):ℝ) ≤ K J)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Summable (fun m : ℕ => if IsUnit (m : ZMod J.D.q) then RankKernel.G J j k u v m else 0) :=
  vanish_summable (vanishes hs J hT hell j k N hk hu hv 0 (by omega))
    (fun m => IsUnit (m : ZMod J.D.q))

theorem scale_ratio (J : Instance) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    S J u / S J v = v/u := by
  have hK : 0 < K J := by linarith [weight_gt J]
  have hq : 0 < (J.D.q:ℝ) := by exact_mod_cast J.D.positive
  rw [S,S]
  field_simp
  ring

/-- **The coprime sum of the zero frequency is its integral.**  A full
set of unit translates costs at most `q` times the single-progression
error of ordinary Euler–Maclaurin, and the conductor cancels against the
scale of the second divisor. -/
theorem coprime_error (hs : DiffTrace.GaussianShift) (hem : EulerMaclaurin) (j k N : ℕ)
    (hN : 2 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : Instance, 1 ≤ T J → 1 < ell J → 4*((N+2:ℕ):ℝ) ≤ K J →
      ∀ u v : ℝ, 0 < u → 0 < v →
      |(∑' m : ℕ, if IsUnit (m : ZMod J.D.q) then RankKernel.G J j k u v m else 0) -
        cq J.D * (∫ x in Ioi (0:ℝ), RankKernel.G J j k u v x)| ≤ C * (v/u) * (v/K J)^N := by
  obtain ⟨D,hD,em⟩ := hem N hN
  obtain ⟨C,hC,hb⟩ := bounds hs j k N (by omega)
  refine ⟨D*C,by positivity,?_⟩
  intro J hT hell hk u v hu hv
  have hq : 0 < (J.D.q:ℝ) := by exact_mod_cast J.D.positive
  letI : NeZero J.D.q := ⟨J.D.positive.ne'⟩
  have hK : 0 < K J := by linarith [weight_gt J]
  have hu' := S_pos J hu
  have hv' := S_pos J hv
  obtain ⟨hi,hg⟩ := hb J hT hell hk u v hu hv
  have ha : Vanish (RankKernel.G J j k u v) :=
    vanishes hs J hT hell j k N hk hu hv 0 (by omega)
  have he := em (RankKernel.G J j k u v) (by simp [RankKernel.G])
    (fun n _ hx => derivative_at hs J hT hell j k hu hv n hx)
    (vanishes hs J hT hell j k N hk hu hv)
    (integrable hs J hT hell j k N (by omega) hk hu hv) hi J.D.q J.D.positive
  have hpos : 0 ≤ D * (J.D.q:ℝ)^(N-1) := mul_nonneg hD.le (pow_nonneg hq.le _)
  rw [cq,residue_sum (q := J.D.q) ha]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (fun b _ =>
    (he b.val).trans (mul_le_mul_of_nonneg_left hg hpos))) ?_
  rw [Finset.sum_const,Finset.card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
  have hphi : (J.D.q.totient : ℝ) ≤ J.D.q := by exact_mod_cast Nat.totient_le _
  have hrest : 0 ≤ D * (J.D.q:ℝ)^(N-1) * (C * (S J u/S J v)/(S J v)^N) :=
    mul_nonneg hpos (div_nonneg (mul_nonneg hC.le (div_nonneg hu'.le hv'.le))
      (pow_nonneg hv'.le _))
  refine (mul_le_mul_of_nonneg_right hphi hrest).trans_eq ?_
  have hz : (J.D.q:ℝ) * (J.D.q:ℝ)^(N-1) = (J.D.q:ℝ)^N := by
    rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  calc (J.D.q:ℝ) * (D * (J.D.q:ℝ)^(N-1) * (C * (S J u/S J v)/(S J v)^N))
      = D*C*(S J u/S J v)*(((J.D.q:ℝ)*(J.D.q:ℝ)^(N-1))/(S J v)^N) := by ring
    _ = D*C*(v/u)*(v/K J)^N := by
        rw [hz,scale_ratio J hu hv,← div_pow,S]
        congr 2
        field_simp
        ring

end QuadraticTwists.Arithmetic.RankEulerZero
