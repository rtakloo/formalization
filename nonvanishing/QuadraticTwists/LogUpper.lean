import QuadraticTwists.FirstEstimate

/-! # Equation (17.1) for the actual complex central values -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Sieve TraceError Transfer MeasureTheory Finset Real ShortGaussian Filter Topology Typical Gaussian
open scoped Classical

/-- The sign consequence of Kohnen–Zagier used in §17.1. -/
def CentralNonnegative (J : ℕ → Instance) :=
  ∀ᶠ k in atTop, ∀ i, 0 ≤ central (J k) i

theorem combine_range {k C s v ε : ℝ} (hc : -root k ≤ 2*C) (hk : 1 < k) (hB : 2 ≤ B k)
    (hl : B k-2*root k-C ≤ s) (hu : s ≤ B k+C)
    (h : v ≤ 1/k + 2*(exp ((-1+1/2)*s + errorConst) +
      exp (-(2:ℝ)*degree k) * exp ((1+1/2)*s + errorConst)))
    (ha : (10*exp (2*C+|errorConst|)) * exp (B k + 2*root k) ≤ exp (B k + ε*√(B k))) :
    2*v ≤ exp (-(B k/2) + ε*√(B k)) := by
  let t := -(B k/2)+2*root k+(2*C+|errorConst|)
  have hr : 0 ≤ root k := rpow_nonneg (by linarith) _
  have h₁ : exp ((-1+1/2)*s + errorConst) ≤ exp t :=
    exp_le_exp.mpr (by unfold t; linarith [le_abs_self errorConst])
  have h₂ : exp (-(2:ℝ)*degree k) * exp ((1+1/2)*s + errorConst) ≤ exp t := by
    rw [← exp_add,exp_le_exp]
    unfold t
    linarith [(degree_bounds k hB).2.2.1,le_abs_self errorConst]
  have h₃ : 1/k ≤ exp t := by
    rw [one_div,← exp_log (zero_lt_one.trans hk),← exp_neg,exp_le_exp]
    have he : B k ≤ log k := Real.log_le_self (log_pos hk).le
    unfold t
    linarith [abs_nonneg errorConst]
  refine le_trans (b := 10*exp t) (by linarith only [h,h₁,h₂,h₃]) ?_
  apply le_of_mul_le_mul_right _ (exp_pos (3*B k/2))
  rw [mul_assoc,← exp_add,← exp_add]
  rw [mul_assoc,← exp_add] at ha
  unfold t
  convert ha using 2 <;> ring_nf

theorem combine {k C s v ε : ℝ} (hk : 1 < k) (hB : 2 ≤ B k)
    (hl : B k-root k-C ≤ s) (hu : s ≤ B k+C)
    (h : v ≤ 1/k + 2*(exp ((-1+1/2)*s + errorConst) +
      exp (-(2:ℝ)*degree k) * exp ((1+1/2)*s + errorConst)))
    (ha : (10*exp (2*C+|errorConst|)) * exp (B k + 2*root k) ≤ exp (B k + ε*√(B k))) :
    2*v ≤ exp (-(B k/2) + ε*√(B k)) := by
  have hr : 0 ≤ root k := rpow_nonneg (by linarith) _
  exact combine_range (k := k) (C := C) (by linarith) hk hB (by linarith) hu h ha

variable (J : ℕ → Instance) (P : Finset ℕ) {a : ℝ}
    (E : PrimeEstimates) (H : FirstMoment.External) (hh : SecondStart.Hecke)
    (hP : ∀ k, forbidden (J k) P = P)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hd : ∀ k, (J k).D = (J 0).D) (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hω : ∀ k i, 0 < weight (J k).F i) (D : Ramanujan) (hn : CentralNonnegative J)
include E H hh hP hw hd hs hω D hn

theorem upper (ha : 0 < a) (ha' : a < 1/3) : (coord J P a).Upper (law J hω) := by
  have ht := control J P E H.petersson hh ha ha' hw hω
  refine ⟨ht.growth,ht.degree,ht.variance,?_⟩
  intro ε he
  obtain ⟨C,_,h⟩ := prime_cost P E
  have hu := first_error J P H hh D ha ha' hw hd hs
  filter_upwards [hw.eventually h,hu,hw.eventually (lengths ha ha'),hn,
    (mass_limit J H.petersson hw).eventually_const_lt (by norm_num : (1:ℝ)/2 < 1),
    hw.eventually (absorb (by positivity : 0 < 10*exp (2*C+|errorConst|)) he)]
    with k hb herr hl hpos hm hab
  let I := J k
  let S := small (box I P a) (Y (K I))
  have hj := degree_bounds (K I) hl.2.1
  have ht' (i : Fin I.F.d) : (coord J P a).weightedL k i =
      Gaussian.F (degree (K I)) (-sumAt I P a i) * central I i := by
    change |central I i| * _ = _
    rw [abs_of_nonneg (hpos i),mul_comm]; rfl
  have ho (i : Fin I.F.d) : 0 ≤ (coord J P a).weightedL k i := by
    rw [ht']
    exact mul_nonneg (F_nonneg hj.2.1 _) (hpos i)
  apply (harmonic_average_le _ _ (hω k) hm.le ho).trans
  rw [funext ht']
  have hp (p : ℕ) (h : p ∈ S) : Nat.Prime p := (Compare.small_mem h).1
  have hα (p : ℕ) (h : p ∈ S) : alpha I.D p ^ 2 = 1/(p:ℝ) :=
    support_alpha (box I P a) (mem_filter.mp h).1
  have ht₁ := tilt_polynomial I.D S hp hα _ hj.1
  have ht₂ := small_eq P I (hP k) hl.2.2.2.1
  change small (box I P a) (Y (K I)) = _ at ht₂
  change B (K I)-root (K I)-C ≤ ∑ p ∈ supportSet P (K I), 1/(p:ℝ) ∧
    (∑ p ∈ supportSet P (K I), 1/(p:ℝ)) ≤ _ at hb
  have hs' : S = supportSet P (K I) := ht₂
  rw [← hs'] at hb
  apply combine (weight_gt I) hl.2.1 hb.1 hb.2 _ hab
  exact (sub_le_iff_le_add.mp (abs_le.mp herr).2).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht₁ (by norm_num)))

def upperEvent (J : ℕ → Instance) (P : Finset ℕ) (ξ : ℝ) (k : ℕ) :=
  univ.filter fun i => (J k).X.central i ≠ 0 ∧
    ShortGaussian.Z J P (J 0).D k i + ξ < centralLog (J k) i

theorem loghi {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun k => ∑ i ∈ upperEvent J P ξ k, weight (J k).F i) atTop (𝓝 0) := by
  have ha : (0:ℝ)<1/4 := by norm_num
  have hb : (1:ℝ)/4<1/3 := by norm_num
  have ht := upper J P E H hh hP hw hd hs hω D hn ha hb
  apply raw_of_rare J H.petersson hw hω
  apply (Coordinate.high_rare ht hξ).sub
  filter_upwards [hs,hw.eventually (lengths ha hb)] with k hk hl
  intro i hi
  obtain ⟨h₀,h₁⟩ := (mem_filter.mp hi).2
  have e := FirstMoment.center_real H (J k) hk i
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · change central (J k) i ≠ 0
    exact fun hz => h₀ (by rw [← e,hz,Complex.ofReal_zero])
  · rw [coordinate_eq J P hP hd hl.2.2.2.1]
    rw [centralLog,← e,Complex.norm_real,Real.norm_eq_abs] at h₁
    exact h₁

end QuadraticTwists.Arithmetic.Joint.LogTilt
