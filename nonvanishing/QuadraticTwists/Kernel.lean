import QuadraticTwists.Complement
import QuadraticTwists.SmoothMellin
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Regularity of the kernel for double Poisson summation, §5
We derive full smoothness of the Bessel factor from the angular integral.
The kernel is extended by zero on the complement of the positive quadrant.
-/

noncomputable section
namespace QuadraticTwists.Arithmetic.Kernel
open Real MeasureTheory Set Filter Topology
open scoped ContDiff
open Complement (Vr Vc I₀)
open Petersson (bessel order argument)
open Functional (V)

def F (J L : Instance) (u v c : ℕ) (p : ℝ × ℝ) : ℂ :=
  if 0 < p.1 ∧ 0 < p.2 then
    ((Vr J (u*p.1)*Vr L p.2 / √(p.1*p.2) * bessel (order J) (4*π*√(v*p.1*p.2)/c):ℝ):ℂ)
  else 0

theorem F_nat (J L : Instance) (u v c m n : ℕ) :
    F J L u v c (m,n) =
      ((V J (u*m) * V L n / (√(m:ℝ) * √(n:ℝ)) * bessel (order J) (argument (v*m) n c) : ℝ):ℂ) := by
  rcases Nat.eq_zero_or_pos m with hm|hm
  · simp [F,hm]
  rcases Nat.eq_zero_or_pos n with hn|hn
  · simp [F,hn]
  unfold F
  dsimp only
  rw [if_pos (And.intro (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)),
    ← Nat.cast_mul u m,Complement.V_nat,Complement.V_nat,Real.sqrt_mul (Nat.cast_nonneg m),
    argument,Nat.cast_mul v m]

theorem zero (J : Instance) (u v : ℕ) :
    (∫ x : ℝ, ∫ y : ℝ, F J J u v J.D.q (x,y)) = (I₀ J u v:ℂ) := by
  let g := fun x y : ℝ => Vr J (u*x)*Vr J y / √(x*y) * bessel (order J) (4*π*√(v*x*y)/J.D.q)
  have he (x : ℝ) : (∫ y : ℝ, F J J u v J.D.q (x,y)) =
      (Ioi (0:ℝ)).indicator (fun x => ((∫ y in Ioi (0:ℝ), g x y:ℝ):ℂ)) x := by
    by_cases h : 0 < x
    · have hf : (fun y : ℝ => F J J u v J.D.q (x,y)) =
          (Ioi (0:ℝ)).indicator (fun y => (g x y:ℂ)) := by
        funext y
        simp [F,h,g,Set.indicator]
      rw [hf,integral_indicator measurableSet_Ioi,integral_complex_ofReal,indicator_of_mem (show x ∈ Ioi (0:ℝ) from h)]
    · simp [F,h,Set.indicator]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioi,integral_complex_ofReal]
  rfl

def angle (n j : ℕ) (t x : ℝ) :=
  cos ((n:ℝ)*x - t*sin x - j*(π/2)) * sin x ^ j

def moment (n j : ℕ) (t : ℝ) := (∫ x in (0:ℝ)..π, angle n j t x) / π

theorem angle_diff (n j : ℕ) (t x : ℝ) :
    HasDerivAt (fun s => angle n j s x) (angle n (j+1) t x) t := by
  unfold angle
  have h := (((((hasDerivAt_id' t).mul_const (sin x)).const_sub ((n:ℝ)*x)).sub_const
    (j*(π/2))).cos).mul_const (sin x ^ j)
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,← sub_sub,cos_sub_pi_div_two,pow_succ]
  convert h using 1
  ring

theorem moment_diff (n j : ℕ) (t : ℝ) :
    HasDerivAt (moment n j) (moment n (j+1) t) t := by
  let μ := volume.restrict (Ioc (0:ℝ) π)
  have hc (k : ℕ) (u : ℝ) : Continuous (angle n k u) := by unfold angle; fun_prop
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := angle n j) (F' := angle n (j+1)) (bound := fun _ => (1:ℝ)) (x₀ := t)
    (show (0:ℝ) < 1 by norm_num) (Eventually.of_forall fun u =>
      (hc j u).aestronglyMeasurable) ((hc j t).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (hc _ t).aestronglyMeasurable (Eventually.of_forall fun x u _ => by
      rw [Real.norm_eq_abs,angle,abs_mul,abs_pow]
      exact mul_le_one₀ (abs_cos_le_one _) (by positivity)
        (pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _)))
    (integrable_const _) (Eventually.of_forall fun x u _ => angle_diff n j u x)
  unfold moment
  simp_rw [intervalIntegral.integral_of_le pi_pos.le]
  exact hd.2.div_const π

theorem bessel_smooth (n : ℕ) : ContDiff ℝ ∞ (bessel n) := by
  have h : ∀ j k : ℕ, ContDiff ℝ k (moment n j) := by
    intro j k
    induction k generalizing j with
    | zero =>
      rw [Nat.cast_zero,contDiff_zero]
      exact continuous_iff_continuousAt.mpr fun t => (moment_diff n j t).continuousAt
    | succ k ih =>
      rw [Nat.cast_succ,contDiff_succ_iff_deriv]
      refine ⟨fun t => (moment_diff n j t).differentiableAt,fun he => ?_,?_⟩
      · simp at he
      rw [show deriv (moment n j) = moment n (j+1) from funext fun t => (moment_diff n j t).deriv]
      exact ih _
  have he : bessel n = moment n 0 := by funext x; simp [moment,bessel,angle]
  rw [he]
  exact contDiff_infty.mpr (h 0)


theorem vr_eq (J : Instance) {x : ℝ} (hx : 0 < x) :
    Vr J x = SmoothMellin.weight J x := by
  rw [SmoothMellin.weight_def J hx]
  simp only [Vr,Vc,Complex.cpow_neg,div_eq_mul_inv]

theorem vr_smooth (J : Instance) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ ∞ (Vr J) x :=
  ((SmoothMellin.smooth_weight J).contDiffAt (Ioi_mem_nhds hx)).congr_of_eventuallyEq
    ((eventually_gt_nhds hx).mono fun _ h => vr_eq J h)

theorem smooth (J L : Instance) {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (c : ℕ)
    {p : ℝ × ℝ} (hx : 0 < p.1) (hy : 0 < p.2) :
    ContDiffAt ℝ ∞ (F J L u v c) p := by
  have h1 : ContDiffAt ℝ ∞ Prod.fst p := contDiffAt_fst
  have h2 : ContDiffAt ℝ ∞ Prod.snd p := contDiffAt_snd
  have h3 := (contDiffAt_const (c := (u:ℝ))).mul h1
  have h4 := (contDiffAt_const (c := (v:ℝ))).mul h1
  have he := ((vr_smooth J (mul_pos (Nat.cast_pos.mpr hu) hx)).comp p h3).mul
    ((vr_smooth L hy).comp p h2)
  have hq := (h1.mul h2).sqrt (mul_pos hx hy).ne'
  have ht := (h4.mul h2).sqrt (mul_pos (mul_pos (Nat.cast_pos.mpr hv) hx) hy).ne'
  have hb := (bessel_smooth (order J)).contDiffAt.comp p
    (((contDiffAt_const (c := 4*π)).mul ht).div_const c)
  have hd := (he.div hq (Real.sqrt_pos.mpr (mul_pos hx hy)).ne').mul hb
  apply (Complex.ofRealCLM.contDiff.contDiffAt.comp p hd).congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.eventually (eventually_gt_nhds hx),
    continuous_snd.continuousAt.eventually (eventually_gt_nhds hy)] with q hq1 hq2
  rw [F,if_pos ⟨hq1,hq2⟩]
  rfl

theorem smooth_cut (J L : Instance) {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (c : ℕ)
    (W : ℝ × ℝ → ℂ) (hw : ContDiff ℝ ∞ W) (hc : HasCompactSupport W)
    (hs : tsupport W ⊆ {p | 0 < p.1 ∧ 0 < p.2}) :
    ContDiff ℝ ∞ (fun p => W p * F J L u v c p) ∧ HasCompactSupport (fun p => W p * F J L u v c p) ∧
      ∀ p, W p * F J L u v c p ≠ 0 → 0 < p.1 ∧ 0 < p.2 := by
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,hc.mul_right (f' := F J L u v c),?_⟩
  · intro p
    by_cases h : p ∈ tsupport W
    · exact hw.contDiffAt.mul (smooth J L hu hv c (hs h).1 (hs h).2)
    · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport W).isOpen_compl.eventually_mem h] with q hq
      have hz : W q = 0 := by_contra fun hn => hq (subset_tsupport W hn)
      simp [hz]
  · intro p h
    exact hs (subset_tsupport W (left_ne_zero_of_mul h))


/-- A one-variable radial majorant, also used with a power weight
to sum absolutely over c. -/
def major (J : Instance) (u : ℕ) (k : ℕ) (x : ℝ) :=
  |Vr J (u*x)| / √x * x ^ k

theorem major_pos (J : Instance) (u k : ℕ) {x : ℝ} (hx : 0 < x) :
    0 ≤ major J u k x := by unfold major; positivity

theorem major_cont (J : Instance) {u : ℕ} (hu : 0 < u) (k : ℕ) :
    ContinuousOn (major J u k) (Ioi 0) := by
  intro x hx
  have h : 0 < x := hx
  have hv := (vr_smooth J (mul_pos (Nat.cast_pos.mpr hu) h)).continuousAt.comp
    (continuousAt_const.mul (continuousAt_id' x))
  exact ((hv.abs.div (continuousAt_id' x).sqrt (Real.sqrt_pos.mpr h).ne').mul
    ((continuousAt_id' x).pow k)).continuousWithinAt

def cost (J : Instance) (u : ℕ) (a : ℝ) := SmoothMellin.massAt a 0 *
     MellinBounds.envelope J 1 a * (u:ℝ)^(-a)

theorem major_bound (J : Instance) {u : ℕ} (hu : 0 < u) (k : ℕ)
    (H : MellinBounds.Inputs) {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    ‖major J u k x‖ ≤ cost J u a * x ^ (-a-1/2+k) := by
  have hu' : 0 < (u:ℝ) := Nat.cast_pos.mpr hu
  have hm : |Vr J (u*x)| ≤ cost J u a * x ^ (-a) := by
    rw [vr_eq J (mul_pos hu' hx),SmoothMellin.right_profile J H ha]
    apply (SmoothMellin.profile_bound J ha.ne' (add_pos (MellinBounds.ell_pos J) ha) 0
      (mul_pos hu' hx)).trans_eq
    rw [Real.mul_rpow hu'.le hx.le,cost]; ring
  rw [norm_of_nonneg (major_pos J u k hx),major]
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm (Real.sqrt_nonneg x))
    (pow_nonneg hx.le k)).trans_eq
  rw [Real.rpow_add hx,Real.rpow_sub hx,Real.rpow_natCast,Real.sqrt_eq_rpow]
  ring

theorem major_integrable (J : Instance) {u : ℕ} (hu : 0 < u) (k : ℕ)
    (H : MellinBounds.Inputs) :
    IntegrableOn (major J u k) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1),integrableOn_union]
  constructor
  · have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le (show (0:ℝ) ≤ 1 by norm_num)).mp
      (intervalIntegral.intervalIntegrable_rpow' (show (-1:ℝ) < -(1/4:ℝ)-1/2+k by
        linarith [Nat.cast_nonneg (α:=ℝ) k]))
    have hm := ((major_cont J hu k).mono (Ioc_subset_Ioi_self (a := (0:ℝ)) (b := 1)))
    apply (hi.integrable.const_mul (cost J u (1/4))).mono' (hm.aestronglyMeasurable measurableSet_Ioc)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact major_bound J hu k H (by norm_num : 0 < (1/4:ℝ)) hx.1
  · have hi := integrableOn_Ioi_rpow_of_lt (show -((k:ℝ)+1)-1/2+k < -1 by linarith)
      (show (0:ℝ) < 1 by norm_num)
    have hm := ((major_cont J hu k).mono (Ioi_subset_Ioi (show (0:ℝ) ≤ 1 by norm_num)))
    apply (hi.integrable.const_mul (cost J u (k+1))).mono' (hm.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact major_bound J hu k H (by positivity : 0 < (k:ℝ)+1) (zero_lt_one.trans hx)


def radial (J : Instance) (u k : ℕ) := (Ioi (0:ℝ)).indicator (major J u k)

def tensor (J L : Instance) (u k : ℕ) (p : ℝ × ℝ) :=
  radial J u k p.1 * radial L 1 k p.2

theorem tensor_integrable (J L : Instance) {u : ℕ} (hu : 0 < u) (k : ℕ)
    (H : MellinBounds.Inputs) : Integrable (tensor J L u k) := by
  rw [Measure.volume_eq_prod]
  exact ((major_integrable J hu k H).integrable_indicator measurableSet_Ioi).mul_prod
    ((major_integrable L one_pos k H).integrable_indicator measurableSet_Ioi)

theorem tensor_nonneg (J L : Instance) (u k : ℕ) (p : ℝ × ℝ) :
    0 ≤ tensor J L u k p := by
  unfold tensor radial
  apply mul_nonneg
  · apply Set.indicator_nonneg
    exact fun _ h => major_pos J u k h
  · apply Set.indicator_nonneg
    exact fun _ h => major_pos L 1 k h

theorem norm_eq (J L : Instance) (u v c : ℕ) (p : ℝ × ℝ) :
    ‖F J L u v c p‖ =
      tensor J L u 0 p * |bessel (order J) (4*π*√(v*p.1*p.2)/c)| := by
  by_cases hx : 0 < p.1
  · by_cases hy : 0 < p.2
    · rw [F,if_pos ⟨hx,hy⟩,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_div,abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_mul hx.le]
      simp only [tensor,radial,indicator_of_mem (show p.1 ∈ Ioi (0:ℝ) from hx),
        indicator_of_mem (show p.2 ∈ Ioi (0:ℝ) from hy),major,pow_zero,mul_one,Nat.cast_one,
        one_mul,div_mul_div_comm]
    · simp [F,hy,tensor,radial,Set.indicator]
  · simp [F,hx,tensor,radial,Set.indicator]

theorem measurable (J L : Instance) {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (c : ℕ) : Measurable (F J L u v c) := by
  let Q : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2}
  have hq : MeasurableSet Q := (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_const measurable_snd)
  have hc : ContinuousOn (F J L u v c) Q :=
    fun _ h => (smooth J L hu hv c h.1 h.2).continuousAt.continuousWithinAt
  classical
  have he : F J L u v c = Q.piecewise (F J L u v c) (fun _ => 0) := by
    funext p
    by_cases h : p ∈ Q
    · rw [piecewise_eq_of_mem Q _ _ h]
    · rw [Set.piecewise,if_neg h,F,if_neg (show ¬ (0 < p.1 ∧ 0 < p.2) from h)]
  rw [he]
  exact hc.measurable_piecewise continuousOn_const hq

theorem integrable (J L : Instance) {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (c : ℕ) (H : MellinBounds.Inputs) : Integrable (F J L u v c) := by
  apply (tensor_integrable J L hu 0 H).mono' (measurable J L hu hv c).aestronglyMeasurable
  exact Eventually.of_forall fun p => (norm_eq J L u v c p).trans_le
    (mul_le_of_le_one_right (tensor_nonneg J L u 0 p) (Petersson.bessel_unit _ _))


theorem integral_zero (J : Instance) {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (H : MellinBounds.Inputs) :
    (∫ p, F J J u v J.D.q p) = (I₀ J u v:ℂ) := by
  rw [Measure.volume_eq_prod,integral_prod _ (integrable J J hu hv J.D.q H),zero]

theorem integral_zero_full (J : Instance) {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (H : MellinBounds.Inputs) (hK : 4 < Sieve.K J) (hd : Complement.DLMF) :
    (∫ p, F J J u v J.D.q p) =
      ((J.D.q / (2*π*√(v:ℝ)) * ∫ x in Ioi (0:ℝ), Complement.G J u v x:ℝ):ℂ) := by
  rw [integral_zero J hu hv H,Complement.zero_integral J (Nat.cast_pos.mpr hv) u hK hd H]

theorem quadratic (J : Instance) (hK : 4 ≤ Sieve.K J) {t : ℝ} (ht : 0 < t) :
    |bessel (order J) t| ≤ t^2 := by
  rcases le_total t 1 with h|h
  · have hv : 2 ≤ order J := by
      exact_mod_cast (show (2:ℝ) ≤ order J by linarith [Petersson.order_eq J])
    apply (Petersson.bessel_power _ _ ht).trans
    have hf : (1:ℝ) ≤ ((order J).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
    apply (div_le_self (by positivity) hf).trans
    exact (pow_le_pow_left₀ (by positivity) (show t/2 ≤ t by linarith) _).trans
      (pow_le_pow_of_le_one ht.le h hv)
  · exact (Petersson.bessel_unit _ _).trans (one_le_pow₀ h)

theorem modulus_bound (J L : Instance) (hK : 4 ≤ Sieve.K J)
    (u : ℕ) {v c : ℕ} (hv : 0 < v) (hc : 0 < c) (p : ℝ × ℝ) :
    ‖F J L u v c p‖ ≤ ((4*π)^2*v*(1/(c:ℝ)^2)) * tensor J L u 1 p := by
  by_cases h : 0 < p.1 ∧ 0 < p.2
  · obtain ⟨hx,hy⟩ := h
    rw [norm_eq]
    refine (mul_le_mul_of_nonneg_left (quadratic J hK (by positivity))
      (tensor_nonneg J L u 0 p)).trans_eq ?_
    rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
    simp only [tensor,radial,indicator_of_mem (show p.1 ∈ Ioi (0:ℝ) from hx),
      indicator_of_mem (show p.2 ∈ Ioi (0:ℝ) from hy),major,pow_zero,pow_one]
    ring
  · rw [F,if_neg h,norm_zero]
    exact mul_nonneg (by positivity) (tensor_nonneg J L u 1 p)

theorem integral_bound (J L : Instance) (hK : 4 ≤ Sieve.K J)
    {u v c : ℕ} (hu : 0 < u) (hv : 0 < v) (hc : 0 < c) (H : MellinBounds.Inputs) :
    (∫ p, ‖F J L u v c p‖) ≤ ((4*π)^2*v*(∫ p, tensor J L u 1 p)) * (1/(c:ℝ)^2) := by
  have ht := (tensor_integrable J L hu 1 H).const_mul ((4*π)^2*v*(1/(c:ℝ)^2))
  apply (integral_mono (integrable J L hu hv c H).norm ht (modulus_bound J L hK u hv hc)).trans_eq
  rw [integral_const_mul]
  ring

theorem summable_integrals (J L : Instance) (hK : 4 ≤ Sieve.K J)
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (H : MellinBounds.Inputs) :
    Summable (fun c : ℕ => ∫ p, ‖F J L u v (c+1) p‖) := by
  have hm := (summable_nat_add_iff (f := fun m : ℕ => 1/(m:ℝ)^2) 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide))
  exact Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (fun c => integral_bound J L hK hu hv (Nat.succ_pos c) H)
    (hm.mul_left ((4*π)^2*v*(∫ p, tensor J L u 1 p)))

end QuadraticTwists.Arithmetic.Kernel
