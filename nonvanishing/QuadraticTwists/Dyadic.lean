import QuadraticTwists.Partition
import QuadraticTwists.SmoothMellin

/-! # An explicit dyadic partition for the positive quadrant
At most two adjacent scales contribute at each positive real argument.
In logarithmic coordinates each factor is a translate of a single bump.
-/
noncomputable section
namespace QuadraticTwists.DoublePoisson.Dyadic
open Set Real
open scoped ContDiff

def scale (m : ℤ) := (2 : ℝ)^m
def bump (x : ℝ) := smoothTransition (2*x-1) - smoothTransition (x-1)
def cut (m : ℤ) (x : ℝ) := bump (x / scale m)
def box (b : ℤ × ℤ) (p : ℝ × ℝ) := cut b.1 p.1 * cut b.2 p.2

theorem scale_pos (m : ℤ) : 0 < scale m := by unfold scale; positivity
theorem scale_add (m : ℤ) : scale (m+1) = scale m * 2 := by
  rw [scale,scale,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one]

theorem scale_mono : Monotone scale := fun _ _ h =>
  zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) h

theorem bump_bounds (x : ℝ) : 0 ≤ bump x ∧ bump x ≤ 1 := by
  unfold bump
  constructor
  · rcases le_total x 1 with h|h
    · rw [smoothTransition.zero_of_nonpos (show x-1 ≤ 0 by linarith),sub_zero]
      exact smoothTransition.nonneg _
    · rw [smoothTransition.one_of_one_le (show 1 ≤ 2*x-1 by linarith)]
      exact sub_nonneg.mpr (smoothTransition.le_one _)
  · exact (sub_le_self _ (smoothTransition.nonneg _)).trans (smoothTransition.le_one _)

theorem bump_support {x : ℝ} (h : bump x ≠ 0) : 1/2 < x ∧ x < 2 := by
  constructor
  · by_contra! hx
    exact h (by rw [bump,smoothTransition.zero_of_nonpos (show 2*x-1 ≤ 0 by linarith),
      smoothTransition.zero_of_nonpos (show x-1 ≤ 0 by linarith),sub_zero])
  · by_contra! hx
    exact h (by rw [bump,smoothTransition.one_of_one_le (show 1 ≤ 2*x-1 by linarith),
      smoothTransition.one_of_one_le (show 1 ≤ x-1 by linarith),sub_self])

theorem cut_support {m : ℤ} {x : ℝ} (h : cut m x ≠ 0) :
    scale m / 2 < x ∧ x < scale m * 2 := by
  obtain ⟨ha,hb⟩ := bump_support h
  have hh := (lt_div_iff₀ (scale_pos m)).mp ha
  have ht := (div_lt_iff₀ (scale_pos m)).mp hb
  constructor <;> linarith

theorem bump_smooth : ContDiff ℝ ∞ bump :=
  (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).sub
    (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

theorem cut_smooth (m : ℤ) : ContDiff ℝ ∞ (cut m) :=
  bump_smooth.comp (contDiff_id.div_const _)

theorem adjacent (x : ℝ) (hx : 0 < x) : ∃ S : Finset ℤ,
    (∀ m, cut m x ≠ 0 → m ∈ S) ∧ (∑ m ∈ S, cut m x) = 1 := by
  obtain ⟨m,hm⟩ := exists_mem_Ico_zpow hx (by norm_num : (1:ℝ) < 2)
  change scale m ≤ x ∧ x < scale (m+1) at hm
  refine ⟨{m,m+1},?_,?_⟩
  · intro l hl
    obtain ⟨ha,hb⟩ := cut_support hl
    have h1 : m ≤ l := by
      by_contra! h
      have hg := scale_mono (show l+1 ≤ m by omega)
      rw [scale_add] at hg
      linarith
    have h2 : l ≤ m+1 := by
      by_contra! h
      have hg := scale_mono (show (m+1)+1 ≤ l by omega)
      rw [scale_add (m+1)] at hg
      linarith
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  · have he : 2*(x / scale (m+1)) = x / scale m := by
      rw [scale_add]
      have hh := scale_pos m
      field_simp
      ring
    have h1 := (one_le_div (scale_pos m)).mpr hm.1
    have h2 := (div_lt_one (scale_pos (m+1))).mpr hm.2
    rw [Finset.sum_pair (by omega : m ≠ m+1),cut,cut,bump,bump,he,
      smoothTransition.one_of_one_le (show 1 ≤ 2*(x / scale m)-1 by linarith),
      smoothTransition.zero_of_nonpos (show x / scale (m+1)-1 ≤ 0 by linarith)]
    ring

theorem unity (p : ℝ × ℝ) (hx : 0 < p.1) (hy : 0 < p.2) :
    HasSum (fun b => box b p) 1 := by
  obtain ⟨S,hs,he⟩ := adjacent _ hx
  obtain ⟨T,ht,hf⟩ := adjacent _ hy
  have hz (b : ℤ × ℤ) (hb : b ∉ S ×ˢ T) : box b p = 0 := by
    by_contra h
    exact hb (Finset.mem_product.mpr ⟨hs _ (left_ne_zero_of_mul h),ht _ (right_ne_zero_of_mul h)⟩)
  have ha := hasSum_sum_of_ne_finset_zero hz
  have val : (∑ b ∈ S ×ˢ T, box b p) = 1 := by
    rw [Finset.sum_product]
    simp only [box]
    rw [← Finset.sum_mul_sum,he,hf,one_mul]
  rwa [val] at ha

def band (m : ℤ) := Icc (scale m/2) (scale m*2)
theorem box_support (b : ℤ × ℤ) :
    Function.support (box b) ⊆ band b.1 ×ˢ band b.2 := by
  intro p hp
  obtain ⟨h₁,h₂⟩ := cut_support (left_ne_zero_of_mul (show box b p ≠ 0 from hp))
  obtain ⟨h₃,h₄⟩ := cut_support (right_ne_zero_of_mul (show box b p ≠ 0 from hp))
  exact ⟨⟨h₁.le,h₂.le⟩,⟨h₃.le,h₄.le⟩⟩

theorem band_pos {m : ℤ} {x : ℝ} (h : x ∈ band m) : 0 < x :=
  (half_pos (scale_pos m)).trans_le h.1

def partition : Partition (ℤ × ℤ) where
  W := box
  smooth b := ((cut_smooth b.1).comp contDiff_fst).mul ((cut_smooth b.2).comp contDiff_snd)
  compact b := HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
    (box_support b)
  quadrant b _ hp := by
    have hh := closure_minimal (box_support b) (isClosed_Icc.prod isClosed_Icc) hp
    exact ⟨band_pos hh.1,band_pos hh.2⟩
  nonneg _ _ := mul_nonneg (bump_bounds _).1 (bump_bounds _).1
  unity := unity


def onLog (t : ℝ) := bump (Real.exp t)
theorem onLog_compact : HasCompactSupport onLog := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := Real.log (1/2)) (b := Real.log 2))
  intro t ht
  obtain ⟨ha,hb⟩ := bump_support (show bump (Real.exp t) ≠ 0 from ht)
  exact ⟨(Real.log_le_iff_le_exp (by norm_num)).mpr ha.le,(Real.le_log_iff_exp_le
    (by norm_num)).mpr hb.le⟩

theorem deriv_compact (j : ℕ) : HasCompactSupport (iteratedDeriv j onLog) := by
  induction j with
  | zero => simpa using onLog_compact
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem shifted (m : ℤ) (x : ℝ) (hx : 0 < x) :
    (fun t : ℝ => cut m (x*Real.exp t)) =
      (fun t : ℝ => onLog (t+Real.log (x/scale m))) := by
  funext t
  rw [onLog,Real.exp_add,Real.exp_log (div_pos hx (scale_pos m)),cut]
  congr 1
  ring

/-- Uniform bounds for every fixed-order logarithmic derivative, also
after replacing the log parameter t by b*t for |b| ≤ 1. -/
theorem log_deriv (j : ℕ) :
    ∃ C : ℝ, ∀ m : ℤ, ∀ x : ℝ, 0 < x → ∀ b : ℝ, |b| ≤ 1 → ∀ t : ℝ,
      |deriv^[j] (fun u : ℝ => cut m (x*Real.exp (b*u))) t| ≤ C := by
  have hh : ContDiff ℝ j onLog := contDiff_infty.mp (bump_smooth.comp Real.contDiff_exp) j
  obtain ⟨C,hC⟩ := (deriv_compact j).exists_bound_of_continuous
    (hh.continuous_iteratedDeriv j le_rfl)
  refine ⟨C,?_⟩
  intro m x hx b hb t
  let s := Real.log (x/scale m)
  have h : ContDiff ℝ j (fun u => onLog (u+s)) :=
    hh.comp (contDiff_id.add contDiff_const)
  have he : (fun u : ℝ => cut m (x*Real.exp (b*u))) = (fun u : ℝ => onLog ((b*u)+s)) :=
    funext fun u => congrFun (shifted m x hx) (b*u)
  rw [he,← iteratedDeriv_eq_iterate,iteratedDeriv_comp_const_mul h b,
      iteratedDeriv_comp_add_const j onLog s,abs_mul,abs_pow]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hb)).trans
    (by simpa [Real.norm_eq_abs] using hC (b*t+s))

end QuadraticTwists.DoublePoisson.Dyadic
