import QuadraticTwists.SmoothMellin
import QuadraticTwists.Complement
/-!
# Summing the zero-frequency complement in §5
An Euler–Maclaurin estimate on individual residue classes suffices.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.EulerZero
open Sieve TraceError Complement Set MeasureTheory SmoothMellin Real Filter Topology

theorem agree (J : Instance) {x : ℝ} (hx : 0 < x) : Vr J x = weight J x := by
  rw [Vr, Vc, weight_def J hx]
  simp only [Complex.cpow_neg, div_eq_mul_inv]

def L (J : Instance) (i : ℕ) := E^[i] (weight J)
def R (J : Instance) (i : ℕ) (x : ℝ) :=
  -(E^[i] (fun t => weight J t - 1) x)

theorem R_diff (J : Instance) (i : ℕ) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (E^[i] (fun t => weight J t - 1)) x := by
  have he : E (fun t => weight J t-1) = E (weight J) := by
    funext t; simp [E,deriv_sub_const]
  cases i with
  | zero => exact (E_diff J 0 hx).sub_const 1
  | succ i =>
    rw [Function.iterate_succ_apply,he,← Function.iterate_succ_apply]
    exact E_diff J _ hx

variable (J : Instance) (u v : ℝ)

theorem L_step (i : ℕ) (hu : 0 < u) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => L J i (u*y)) (L J (i+1) (u*x)/x) x := by
  have h := (E_diff J i (mul_pos hu hx)).hasDerivAt.comp x ((hasDerivAt_id' x).const_mul u)
  simp only [L,Function.iterate_succ_apply']
  convert h using 1
  unfold E
  field_simp; ring

theorem R_step (i : ℕ) (hv : 0 < v) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => R J i (v*y)) (R J (i+1) (v*x)/x) x := by
  have h := ((R_diff J i (mul_pos hv hx)).hasDerivAt.comp x ((hasDerivAt_id' x).const_mul v)).neg
  simp only [R,Function.iterate_succ_apply']
  convert h using 1
  unfold E
  field_simp; ring

def jet : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ
  | 0,i,k,l,x => (L J i (u*x) * R J k (v*x)) / x^(l+1)
  | n+1,i,k,l,x => jet n (i+1) k (l+1) x + jet n i (k+1) (l+1) x -
                      (l+1:ℝ)*jet n i k (l+1) x

theorem jet_diff (hu : 0 < u) (hv : 0 < v) (n i k l : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (jet J u v n i k l) (jet J u v (n+1) i k l x) x := by
  induction n generalizing i k l with
  | zero =>
    have h := ((L_step J u i hu hx).mul (R_step J v k hv hx)).div
      ((hasDerivAt_id' x).pow (l+1)) (pow_ne_zero _ hx.ne')
    simp only [jet]
    convert h using 1
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ]
    field_simp
    ring
  | succ n ih =>
    exact ((ih (i+1) k (l+1)).add (ih i (k+1) (l+1))).sub
      ((ih i k (l+1)).const_mul (l+1:ℝ))


def T (J : Instance) (v : ℝ) := K J * J.D.q / v
theorem T_pos (hv : 0 < v) : 0 < T J v := by
  have hK : 0 < K J := by linarith [weight_gt J]
  have hq : 0 < (J.D.q:ℝ) := by exact_mod_cast J.D.positive
  unfold T
  positivity

theorem scaled_pos {x : ℝ} :
    x / T J v = v*x/(K J * J.D.q) := by
  rw [T,div_div_eq_mul_div,mul_comm x]

def costAt (i d : ℕ) := 1+|upperAt i 1|+|lowerAt i d|
theorem cost_pos (i d : ℕ) : 0 < costAt i d := by unfold costAt; positivity

theorem LR (H : MellinBounds.Inputs) (i d : ℕ) (hd : 1 ≤ d)
    (hk : 4*(d:ℝ) ≤ K J) (hv : 0 < v) {x : ℝ} (hx : 0 < x) :
    |L J i (v*x)| ≤ costAt i d * min 1 (T J v / x) ∧
    |R J i (v*x)| ≤ costAt i d * min 1 ((x / T J v)^d) := by
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have ht := T_pos J v hv
  have he : 2*(d:ℝ) ≤ MellinBounds.ell J := by rw [MellinBounds.twice_ell] at hk; linarith
  have ha : |L J i (v*x)| ≤ |upperAt i 1| * (T J v / x) := by
    have h := high J H i (m := 1) (by norm_num) (by push_cast; linarith) (mul_pos hv hx)
    rw [pow_one,← div_div] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (show 0 ≤ T J v / x by positivity))
  have hb : |R J i (v*x)| ≤ |lowerAt i d| * (x/T J v)^d := by
    rw [R,abs_neg,scaled_pos J v (x := x)]
    exact (low J H i (by linarith) he (mul_pos hv hx)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (by
        rw [← scaled_pos J v (x := x)]; positivity) _))
  have hp : |L J i (v*x)| ≤ |R J i (v*x)| + 1 ∧ |R J i (v*x)| ≤ |L J i (v*x)|+1 := by
    simpa only [L,R,abs_neg] using paired J i (v*x)
  have ht₁ : |upperAt i 1| ≤ costAt i d := by unfold costAt; linarith [abs_nonneg (lowerAt i d)]
  have ht₂ : |lowerAt i d| ≤ costAt i d := by unfold costAt; linarith [abs_nonneg (upperAt i 1)]
  by_cases hx' : x ≤ T J v
  · have hmin := pow_le_one₀ (show 0 ≤ x / T J v by positivity) ((div_le_one ht).mpr hx') (n := d)
    rw [min_eq_left ((one_le_div hx).mpr hx'),min_eq_right hmin,mul_one]
    refine ⟨?_, hb.trans (mul_le_mul_of_nonneg_right ht₂ (by positivity))⟩
    have hr := hb.trans (mul_le_of_le_one_right (abs_nonneg _) hmin)
    unfold costAt; linarith [abs_nonneg (upperAt i 1)]
  · have hx'' := le_of_not_ge hx'
    have hmin := (div_le_one hx).mpr hx''
    rw [min_eq_right hmin,min_eq_left (one_le_pow₀ ((one_le_div ht).mpr hx'')),mul_one]
    refine ⟨ha.trans (mul_le_mul_of_nonneg_right ht₁ (by positivity)),?_⟩
    have hl := ha.trans (mul_le_of_le_one_right (abs_nonneg _) hmin)
    unfold costAt; linarith [abs_nonneg (lowerAt i d)]

def major (d n : ℕ) (x : ℝ) :=
  min 1 (T J u / x) * min 1 ((x / T J v)^d) / x^(n+1)

theorem jet_bound (H : MellinBounds.Inputs) (n i k l d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : Instance, 4*(d:ℝ) ≤ K J → ∀ u v : ℝ, 0 < u → 0 < v →
      ∀ x : ℝ, 0 < x → |jet J u v n i k l x| ≤ C * major J u v d (n+l) x := by
  induction n generalizing i k l with
  | zero =>
    refine ⟨costAt i d * costAt k d,mul_pos (cost_pos _ _) (cost_pos _ _),?_⟩
    intro J hk u v hu hv x hx
    rw [jet,abs_div,abs_mul,abs_of_pos (by positivity : 0 < x^(l+1))]
    refine le_trans (div_le_div_of_nonneg_right
      (mul_le_mul (LR J u H i d hd hk hu hx).1 (LR J v H k d hd hk hv hx).2
      (abs_nonneg _) ((abs_nonneg _).trans (LR J u H i d hd hk hu hx).1)) (by positivity)) ?_
    rw [major,Nat.zero_add]
    exact le_of_eq (by ring)
  | succ n ih =>
    obtain ⟨A,hA,a⟩ := ih (i+1) k (l+1)
    obtain ⟨B,hB,b⟩ := ih i (k+1) (l+1)
    obtain ⟨D,hD,e⟩ := ih i k (l+1)
    refine ⟨A+B+(l+1:ℝ)*D,by positivity,?_⟩
    intro J hk u v hu hv x hx
    rw [jet,show n+1+l = n+(l+1) by omega,add_mul (A+B),add_mul A B,mul_assoc ((l:ℝ)+1)]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos (show 0 < (l+1:ℝ) by positivity)]
    exact add_le_add ((abs_add_le _ _).trans
      (add_le_add (a J hk u v hu hv x hx) (b J hk u v hu hv x hx)))
        (mul_le_mul_of_nonneg_left (e J hk u v hu hv x hx) (by positivity))


theorem at_zero (_hu : 0 < u) (hv : 0 < v) (j n : ℕ) (hn : n ≤ j)
    {x : ℝ} (hx : 0 < x) :
    major J u v (j+1) n x ≤ x^(j-n) / (T J v)^(j+1) := by
  have ht := T_pos J v hv
  unfold major
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul (min_le_left _ _)
    (min_le_right _ _) (by positivity) zero_le_one) (by positivity)) ?_
  rw [one_mul,div_pow]
  have he : x^(j+1) = x^(j-n)*x^(n+1) := by rw [← pow_add,show j-n+(n+1)=j+1 by omega]
  rw [he]
  exact le_of_eq (by field_simp; ring)

theorem at_top (hu : 0 < u) (hv : 0 < v) (d n : ℕ)
    {x : ℝ} (hx : 0 < x) :
    major J u v d n x ≤ 1 / x^(n+1) ∧ major J u v d n x ≤ T J u / x^(n+2) := by
  have ht := T_pos J v hv
  have hs := T_pos J u hu
  unfold major
  constructor
  · refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact (mul_le_mul (min_le_left _ _) (min_le_left _ _) (by positivity) zero_le_one).trans_eq
      (one_mul _)
  · refine le_trans (div_le_div_of_nonneg_right (mul_le_mul (min_le_right _ _)
      (min_le_left _ _) (by positivity) (by positivity)) (by positivity)) ?_
    rw [mul_one,pow_succ x (n+1)]
    exact le_of_eq (by field_simp; exact Or.inl (mul_comm _ _))

def Vanish (f : ℝ → ℝ) : Prop :=
  (∃ C : ℝ, ∀ x : ℝ, 0 < x → x ≤ 1 → |f x| ≤ C*x) ∧
  (∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → |f x| ≤ C/x^2)

theorem edge (H : MellinBounds.Inputs) (hu : 0 < u) (hv : 0 < v)
    (j : ℕ) (hk : 4*((j+1:ℕ):ℝ) ≤ K J)
    (n : ℕ) (hn : n < j) : Vanish (jet J u v n 0 0 0) := by
  obtain ⟨C,hc,h⟩ := jet_bound H n 0 0 0 (j+1) (by omega)
  have hs := T_pos J u hu
  have ht := T_pos J v hv
  constructor
  · refine ⟨C/(T J v)^(j+1),?_⟩
    intro x hx hx'
    have hl := (h J hk u v hu hv x hx).trans (mul_le_mul_of_nonneg_left
      (at_zero J u v hu hv j n hn.le hx) hc.le)
    apply hl.trans
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (pow_le_of_le_one hx.le hx' (by omega)) (by positivity)) hc.le
  · refine ⟨C*T J u,?_⟩
    intro x hx
    have hx' := zero_lt_one.trans_le hx
    have hl := (h J hk u v hu hv x hx').trans (mul_le_mul_of_nonneg_left
      (at_top J u v hu hv (j+1) n hx').2 hc.le)
    apply hl.trans
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hs.le (by positivity)
      (pow_le_pow_right₀ hx (by omega))) hc.le


theorem l1_generic (f : ℝ → ℝ) (fc : ContinuousOn f (Ioi 0))
    {j : ℕ} (hj : 1 ≤ j) {C t : ℝ} (hc : 0 < C) (ht : 0 < t)
    (hl : ∀ x : ℝ, 0 < x → |f x| ≤ C/t^(j+1))
    (hr : ∀ x : ℝ, 0 < x → |f x| ≤ C/x^(j+1)) :
    IntegrableOn f (Ioi 0) ∧ (∫ x in Ioi (0:ℝ), |f x|) ≤ 2*C/t^j := by
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hj'' : -((j:ℝ)+1) < -1 := by linarith
  let D := C/t^(j+1)
  let U := fun x : ℝ => C*x^(-((j:ℝ)+1))
  have hU (x : ℝ) (hx : x ∈ Ioi t) : |f x| ≤ U x := by
    have hx' : 0 < x := ht.trans hx
    unfold U
    rw [Real.rpow_neg hx'.le, ← Nat.cast_succ,Real.rpow_natCast,← div_eq_mul_inv]
    exact hr x hx'
  have ha : IntegrableOn (fun _ : ℝ => D) (Ioc 0 t) :=
    integrableOn_const.mpr (Or.inr (by simp))
  have hb : IntegrableOn U (Ioi t) := (integrableOn_Ioi_rpow_of_lt hj'' ht).const_mul C
  have a : IntegrableOn f (Ioc 0 t) := by
    apply ha.mono' ((fc.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs]
    exact hl x hx.1
  have b : IntegrableOn f (Ioi t) := by
    apply hb.mono' ((fc.mono (Ioi_subset_Ioi ht.le)).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs]
    exact hU x hx
  rw [← Ioc_union_Ioi_eq_Ioi ht.le,integrableOn_union,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi a.abs b.abs]
  refine ⟨⟨a,b⟩, (add_le_add (setIntegral_mono_on a.abs ha measurableSet_Ioc
    (fun x hx => hl x hx.1)) (setIntegral_mono_on b.abs hb measurableSet_Ioi hU)).trans ?_⟩
  unfold D U
  rw [setIntegral_const,Real.volume_real_Ioc_of_le ht.le,sub_zero,smul_eq_mul,
      integral_const_mul,integral_Ioi_rpow_of_lt hj'' ht,
      show -((j:ℝ)+1)+1 = -(j:ℝ) by ring,Real.rpow_neg ht.le,Real.rpow_natCast]
  have ha' : t * (C/t^(j+1)) = C/t^j := by rw [pow_succ]; field_simp; ring
  rw [ha', neg_div_neg_eq, mul_div_assoc',← div_eq_mul_inv,mul_div_assoc (2:ℝ) C]
  have hz := div_le_self (show 0 ≤ C / t^j by positivity) hj'
  linarith

theorem derivative_L1 (j : ℕ) (hj : 1 ≤ j) (H : MellinBounds.Inputs) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : Instance, 4*((j+1:ℕ):ℝ) ≤ K J → ∀ u v : ℝ,
      0 < u → 0 < v → IntegrableOn (jet J u v j 0 0 0) (Ioi 0) ∧
      (∫ x in Ioi (0:ℝ), |jet J u v j 0 0 0 x|) ≤ C/(T J v)^j := by
  obtain ⟨C,hC,h⟩ := jet_bound H j 0 0 0 (j+1) (by omega)
  refine ⟨2*C,by positivity,?_⟩
  intro J hk u v hu hv
  have fc : ContinuousOn (jet J u v j 0 0 0) (Ioi 0) :=
    fun x hx => (jet_diff J u v hu hv j 0 0 0 hx).continuousAt.continuousWithinAt
  apply l1_generic _ fc hj hC (T_pos J v hv)
  · intro x hx
    apply (h J hk u v hu hv x hx).trans
    rw [div_eq_mul_one_div C]
    exact mul_le_mul_of_nonneg_left (by simpa using at_zero J u v hu hv j j le_rfl hx) hC.le
  · intro x hx
    apply (h J hk u v hu hv x hx).trans
    rw [div_eq_mul_one_div C]
    exact mul_le_mul_of_nonneg_left (at_top J u v hu hv (j+1) j hx).1 hC.le


def ladder (J : Instance) (u v : ℝ) (n : ℕ) : ℝ → ℝ := jet J u v n 0 0 0

theorem ladder_zero (hu : 0 < u) (hv : 0 < v) {x : ℝ} (hx : 0 ≤ x) :
    ladder J u v 0 x = G J u v x := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simp [ladder,jet,G]
  · simp [ladder,jet,L,R,G,agree J (mul_pos hu h),agree J (mul_pos hv h)]

theorem derivative (hu : 0 < u) (hv : 0 < v) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    deriv^[j] (G J u v) x = ladder J u v j x := by
  induction j generalizing x with
  | zero => exact (ladder_zero J u v hu hv hx.le).symm
  | succ j ih =>
    have he : deriv^[j] (G J u v) =ᶠ[𝓝 x] ladder J u v j :=
      (lt_mem_nhds hx).mono fun y hy => ih hy
    rw [Function.iterate_succ_apply',he.deriv_eq]
    exact (jet_diff J u v hu hv j 0 0 0 hx).deriv

theorem derivative_at (hu : 0 < u) (hv : 0 < v) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv^[j] (G J u v)) (deriv^[j+1] (G J u v) x) x := by
  have he : deriv^[j] (G J u v) =ᶠ[𝓝 x] ladder J u v j :=
    (lt_mem_nhds hx).mono fun y hy => derivative J u v hu hv j hy
  rw [derivative J u v hu hv _ hx]
  exact (jet_diff J u v hu hv j 0 0 0 hx).congr_of_eventuallyEq he

theorem bounds (j : ℕ) (hj : 1 ≤ j) (H : MellinBounds.Inputs) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : Instance, 4*((j+1:ℕ):ℝ) ≤ K J → ∀ u v : ℝ,
      0 < u → 0 < v → IntegrableOn (deriv^[j] (G J u v)) (Ioi 0) ∧
      (∫ x in Ioi (0:ℝ), |deriv^[j] (G J u v) x|) ≤ C/(T J v)^j := by
  obtain ⟨C,hc,hh⟩ := derivative_L1 j hj H
  refine ⟨C,hc,?_⟩
  intro J hk u v hu hv
  obtain ⟨hi,he⟩ := hh J hk u v hu hv
  exact ⟨hi.congr_fun (fun x hx => (derivative J u v hu hv j hx).symm) measurableSet_Ioi,
    (setIntegral_congr_fun measurableSet_Ioi
      (fun x hx => congrArg abs (derivative J u v hu hv j hx))).trans_le he⟩

theorem vanishes (H : MellinBounds.Inputs) (hu : 0 < u) (hv : 0 < v)
    (j : ℕ) (hk : 4*((j+1:ℕ):ℝ) ≤ K J)
    (n : ℕ) (hn : n < j) : Vanish (deriv^[n] (G J u v)) := by
  obtain ⟨⟨A,hA⟩,⟨B,hB⟩⟩ := edge J u v H hu hv j hk n hn
  exact ⟨⟨A,fun x hx hx' => (congrArg abs (derivative J u v hu hv n hx)).trans_le (hA x hx hx')⟩,
    ⟨B,fun x hx => (congrArg abs (derivative J u v hu hv n (zero_lt_one.trans_le hx))).trans_le
      (hB x hx)⟩⟩

open scoped Classical

theorem vanish_integrable {f : ℝ → ℝ} (h : Vanish f) (fc : ContinuousOn f (Ioi 0)) :
    IntegrableOn f (Ioi 0) := by
  obtain ⟨⟨C,hl⟩,⟨D,hr⟩⟩ := h
  let B := 1+|C|+|D|
  have hb : 0 < B := by unfold B; positivity
  refine (l1_generic f fc (j := 1) le_rfl hb zero_lt_one ?_ ?_).1
  · intro x hx
    rw [one_pow,div_one]
    rcases le_total x 1 with h'|h'
    · refine (hl x hx h').trans ?_
      unfold B
      linarith [(mul_le_mul_of_nonneg_right (le_abs_self C) hx.le).trans
        (mul_le_of_le_one_right (abs_nonneg C) h'),abs_nonneg D]
    · exact (hr x h').trans ((div_le_div_of_nonneg_right (show D ≤ B by
        unfold B;linarith [le_abs_self D,abs_nonneg C]) (by positivity)).trans
        (div_le_self hb.le (one_le_pow₀ h')))
  · intro x hx
    rcases le_total x 1 with h'|h'
    · apply (hl x hx h').trans
      refine le_trans ?_ (le_div_self hb.le (by positivity) (pow_le_one₀ hx.le h'))
      unfold B
      linarith [(mul_le_mul_of_nonneg_right (le_abs_self C) hx.le).trans
        (mul_le_of_le_one_right (abs_nonneg C) h'),abs_nonneg D]
    · exact (hr x h').trans (div_le_div_of_nonneg_right
        (by unfold B;linarith [le_abs_self D,abs_nonneg C]) (by positivity))

theorem integrable (H : MellinBounds.Inputs) (hu : 0 < u) (hv : 0 < v) (hk : 8 ≤ K J) :
    IntegrableOn (G J u v) (Ioi 0) := by
  apply vanish_integrable (vanishes J u v H hu hv 1 (by norm_num; exact hk) 0 zero_lt_one)
  exact fun x hx => (derivative_at J u v hu hv 0 hx).continuousAt.continuousWithinAt

theorem vanish_summable {f : ℝ → ℝ} (h : Vanish f) (p : ℕ → Prop) [DecidablePred p] :
    Summable (fun m : ℕ => if p m then f m else 0) := by
  obtain ⟨D,hd⟩ := h.2
  apply Summable.of_norm_bounded_eventually (fun m : ℕ => |D| * (1/(m:ℝ)^2))
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left _)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [Real.norm_eq_abs,mul_one_div]
  split
  · exact (hd _ (by exact_mod_cast hm)).trans
      (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))
  · rw [abs_zero]; positivity

theorem summable (H : MellinBounds.Inputs) (hu : 0 < u) (hv : 0 < v) (hk : 8 ≤ K J) :
    Summable (fun m : ℕ => if IsUnit (m : ZMod J.D.q) then G J u v m else 0) :=
  vanish_summable (vanishes J u v H hu hv 1 (by norm_num; exact hk) 0 zero_lt_one)
    (fun m => IsUnit (m : ZMod J.D.q))

/-- Ordinary Euler–Maclaurin on a translated progression, with the
periodic Bernoulli remainder bounded in absolute value. All boundary
terms vanish. The summand at zero is always zero. -/
def EulerMaclaurin : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∃ D : ℝ, 0 < D ∧ ∀ f : ℝ → ℝ, f 0 = 0 →
    (∀ n : ℕ, ∀ x : ℝ, 0 < x → HasDerivAt (deriv^[n] f) (deriv^[n+1] f x) x) →
    (∀ n : ℕ, n < j → Vanish (deriv^[n] f)) →
    IntegrableOn f (Ioi 0) → IntegrableOn (deriv^[j] f) (Ioi 0) →
    ∀ q : ℕ, 0 < q → ∀ b : ZMod q,
    |(∑' m : ℕ, if (m : ZMod q) = b then f m else 0) -
      (∫ x in Ioi (0:ℝ), f x) / q| ≤
      D * (q:ℝ)^(j-1) * (∫ x in Ioi (0:ℝ), |deriv^[j] f x|)

open Finset

theorem units_sum {q : ℕ} [NeZero q] (m : ℕ) (x : ℝ) :
    (∑ b : (ZMod q)ˣ, if (m : ZMod q) = ↑b then x else 0) =
      @ite ℝ _ (Classical.propDecidable (IsUnit (m : ZMod q))) x 0 := by
  by_cases h : IsUnit (m : ZMod q)
  · rw [if_pos h]
    obtain ⟨a,ha⟩ := h
    rw [← ha]
    simp only [← Units.ext_iff,sum_ite_eq,Finset.mem_univ,if_true]
  · rw [if_neg h]
    apply sum_eq_zero
    intro b _
    rw [if_neg]
    intro he
    apply h
    rw [he]
    exact b.isUnit

theorem residue_sum {q : ℕ} [NeZero q] {f : ℝ → ℝ} (h : Vanish f) (I : ℝ) :
    (∑' m : ℕ, @ite ℝ _ (Classical.propDecidable (IsUnit (m : ZMod q))) (f m) 0) - (q.totient:ℝ) / q * I =
      ∑ b : (ZMod q)ˣ, ((∑' m : ℕ, if (m : ZMod q) = ↑b then f m else 0) - I/q) := by
  have he (b : (ZMod q)ˣ) (_ : b ∈ Finset.univ) :=
    vanish_summable h (fun m => (m : ZMod q) = ↑b)
  have he' := Summable.tsum_finsetSum (f := fun (b : (ZMod q)ˣ) (m : ℕ) =>
    if (m : ZMod q) = ↑b then f m else 0) he
  rw [sum_sub_distrib,← he']
  simp_rw [units_sum]
  rw [sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
  ring


/-- A full set of unit translates costs at most q times the
single-progression error. No bound on the number of divisors is needed. -/
theorem coprime_error (j : ℕ) (hj : 2 ≤ j) (H : MellinBounds.Inputs) (hem : EulerMaclaurin) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : Instance, 4*((j+1:ℕ):ℝ) ≤ K J →
      ∀ u v : ℝ, 0 < u → 0 < v →
      |(∑' m : ℕ, if IsUnit (m : ZMod J.D.q) then G J u v m else 0) -
        cq J.D * (∫ x in Ioi (0:ℝ), G J u v x)| ≤ C * (v / K J)^j := by
  obtain ⟨D,hD,em⟩ := hem j hj
  obtain ⟨C,hC,hb⟩ := bounds j (by omega) H
  refine ⟨D*C,by positivity,?_⟩
  intro J hk u v hu hv
  have hn : 8 ≤ K J := by
    have h : (2:ℝ) ≤ j := by exact_mod_cast hj
    push_cast at hk
    linarith
  have hq : 0 < (J.D.q:ℝ) := by exact_mod_cast J.D.positive
  letI : NeZero J.D.q := ⟨J.D.positive.ne'⟩
  have ht := T_pos J v hv
  obtain ⟨hi,hg⟩ := hb J hk u v hu hv
  have ha : Vanish (G J u v) := vanishes J u v H hu hv j hk 0 (by omega)
  have he := em (G J u v) (by simp [G]) (fun n _ hx => derivative_at J u v hu hv n hx)
    (vanishes J u v H hu hv j hk) (integrable J u v H hu hv hn) hi J.D.q J.D.positive
  rw [cq,residue_sum (q := J.D.q) ha]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (sum_le_sum (fun b _ => (he b.val).trans (mul_le_mul_of_nonneg_left hg
    (by positivity))))
  rw [sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
  have hφ : (J.D.q.totient : ℝ) ≤ J.D.q := by exact_mod_cast Nat.totient_le _
  apply (mul_le_mul_of_nonneg_right hφ (by positivity)).trans_eq
  have hK : 0 < K J := by linarith
  have hz : (J.D.q:ℝ) * (J.D.q:ℝ)^(j-1) = (J.D.q:ℝ)^j := by
    rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  calc
    _ = D*C * (((J.D.q:ℝ)*(J.D.q:ℝ)^(j-1))/(T J v)^j) := by ring
    _ = D*C * (v / K J)^j := by
      rw [hz,← div_pow, T]
      congr 2
      field_simp
      ring


theorem estimates_free {η A : ℝ} (hη : 0 < η) (_hA : 0 < A)
    (H : MellinBounds.Inputs) (hem : EulerMaclaurin) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → ∀ u v : ℕ, 0 < u → 0 < v →
      (v:ℝ) ≤ K J ^ (1-η) →
      |(∑' m : ℕ, if IsUnit (m : ZMod J.D.q) then G J u v m else 0) -
        cq J.D * (∫ x in Ioi (0:ℝ), G J u v x)| ≤ C * K J ^ (-A) := by
  obtain ⟨j,hj⟩ := exists_nat_gt (max (A/η) 1)
  have hj₂ : 2 ≤ j := by
    have h : (1:ℝ) < j := lt_of_le_of_lt (le_max_right _ _) hj
    exact (show 1 < j by exact_mod_cast h)
  have hj₃ := (div_lt_iff₀ hη).mp (lt_of_le_of_lt (le_max_left _ _) hj)
  obtain ⟨C,hc,hh⟩ := coprime_error j hj₂ H hem
  refine ⟨C,4*((j+1:ℕ):ℝ),hc,?_⟩
  intro J hk u v hu hv hV
  have hp : 0 < K J := zero_lt_one.trans (weight_gt _)
  refine (hh J hk u v (by exact_mod_cast hu) (by exact_mod_cast hv)).trans ?_
  apply mul_le_mul_of_nonneg_left _ hc.le
  have h : (v : ℝ) / K J ≤ K J ^ (-η) := by
    rw [div_le_iff₀ hp,← Real.rpow_add_one hp.ne',neg_add_eq_sub]
    exact hV
  apply (pow_le_pow_left₀ (by positivity) h j).trans
  rw [← Real.rpow_mul_natCast hp.le]
  exact Real.rpow_le_rpow_of_exponent_le (weight_gt _).le (by linarith)

theorem estimates {η A : ℝ} (hη : 0 < η) (hA : 0 < A)
    (H : MellinBounds.Inputs) (hem : EulerMaclaurin) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → ∀ u v : ℕ, 0 < u → 0 < v →
      (J.D.q:ℝ) ≤ K J → (v:ℝ) ≤ K J ^ (1-η) →
      |(∑' m : ℕ, if IsUnit (m : ZMod J.D.q) then G J u v m else 0) -
        cq J.D * (∫ x in Ioi (0:ℝ), G J u v x)| ≤ C * K J ^ (-A) := by
  obtain ⟨C,K₀,hc,hh⟩ := estimates_free hη hA H hem
  exact ⟨C,K₀,hc,fun J hk u v hu hv _ hv' => hh J hk u v hu hv hv'⟩

end QuadraticTwists.Arithmetic.EulerZero
