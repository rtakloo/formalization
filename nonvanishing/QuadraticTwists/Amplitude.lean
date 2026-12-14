import QuadraticTwists.Frequency
import Mathlib.Analysis.Calculus.Deriv.Support

/-! # Directional derivatives of logarithmic dyadic amplitudes -/
noncomputable section
namespace QuadraticTwists.Frequency
open Real Filter Topology Arithmetic
open Arithmetic.Sieve (K)
open DoublePoisson.Dyadic (scale scale_pos bump bump_smooth)
open scoped ContDiff

namespace Amplitude

/-- Mellin lines ±1 suffice simultaneously in all derivative orders. -/
def amount (n : ℕ) := 1 + SmoothMellin.upperAt n 1 + SmoothMellin.lowerAt n 1

theorem vertical (H : MellinBounds.Inputs) (J : Instance) (hk : 4 ≤ K J)
    (n : ℕ) {x : ℝ} (hx : 0 < x) :
    |SmoothMellin.E^[n] (SmoothMellin.weight J) x| ≤ amount n := by
  have hq : 0 < (J.D.q:ℝ) := Nat.cast_pos.mpr J.D.positive
  have h₀ : 0 < K J := by linarith
  have hr : 2*(↑(1:ℕ):ℝ) ≤ MellinBounds.ell J := by
    rw [MellinBounds.twice_ell] at hk
    push_cast
    linarith
  have hu : 0 ≤ SmoothMellin.upperAt n 1 :=
    mul_nonneg (SmoothMellin.massAt_nonneg _ _) (by positivity)
  have hl : 0 ≤ SmoothMellin.lowerAt n 1 :=
    mul_nonneg (SmoothMellin.massAt_nonneg _ _) (by positivity)
  unfold amount
  rcases le_total (K J * J.D.q) x with h|h
  · apply (SmoothMellin.high J H n (m := 1) (by norm_num) (by linarith) hx).trans
    rw [pow_one]
    exact (mul_le_of_le_one_right hu ((div_le_one hx).mpr h)).trans (by linarith)
  · have h₁ := (SmoothMellin.paired J n x).1
    have h₂ := SmoothMellin.low J H n (by norm_num) hr hx
    rw [pow_one] at h₂
    have h₃ := h₂.trans (mul_le_of_le_one_right hl ((div_le_one (by positivity)).mpr h))
    linarith

def cutoff (x : ℝ) := bump (exp x) * exp (x/2)

theorem cutoff_smooth (n : ℕ) : ContDiff ℝ ∞ (deriv^[n] cutoff) := by
  induction n with
  | zero =>
    exact (bump_smooth.comp Real.contDiff_exp).mul (Real.contDiff_exp.comp (contDiff_id.div_const _))
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (contDiff_infty_iff_deriv.mp ih).2

theorem cutoff_compact (n : ℕ) : HasCompactSupport (deriv^[n] cutoff) := by
  induction n with
  | zero =>
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := log (1/2)) (b := log 2))
    intro x hx
    have hh := DoublePoisson.Dyadic.bump_support
      (left_ne_zero_of_mul (show bump (exp x) * exp (x/2) ≠ 0 from hx))
    have h₁ := Real.log_le_log (by norm_num : (0:ℝ)<1/2) hh.1.le
    have h₂ := Real.log_le_log (Real.exp_pos _) hh.2.le
    rw [Real.log_exp] at h₁ h₂
    exact ⟨h₁,h₂⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.deriv

theorem cutoff_bounds : ∃ D : ℕ → ℝ, ∀ n x, |deriv^[n] cutoff x| ≤ D n := by
  have h (n : ℕ) : ∃ c : ℝ, ∀ x, |deriv^[n] cutoff x| ≤ c := by
    obtain ⟨c,hc⟩ := (show IsCompact (tsupport (deriv^[n] cutoff)) from cutoff_compact n).exists_bound_of_continuousOn (cutoff_smooth n).continuous.continuousOn
    refine ⟨max c 0,?_⟩
    intro x
    by_cases hx : deriv^[n] cutoff x = 0
    · rw [hx,abs_zero]
      exact le_max_right _ _
    rw [← Real.norm_eq_abs]
    exact (hc x (subset_tsupport _ (show x ∈ Function.support (deriv^[n] cutoff) from hx))).trans
      (le_max_left _ _)
  exact ⟨fun n => (h n).choose,fun n => (h n).choose_spec⟩


def tail (a : ℕ → ℝ) := fun j => a (j+1)

def leibniz : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ
  | 0,a,b => a 0 * b 0
  | n+1,a,b => leibniz n (tail a) b + leibniz n a (tail b)

theorem leibniz_bound {a b X Y : ℕ → ℝ} (n : ℕ)
    (ha : ∀ j, |a j| ≤ X j) (hb : ∀ j, |b j| ≤ Y j) :
    |leibniz n a b| ≤ leibniz n X Y := by
  induction n generalizing a b X Y with
  | zero =>
    rw [leibniz,leibniz,abs_mul]
    exact mul_le_mul (ha 0) (hb 0) (abs_nonneg _) ((abs_nonneg _).trans (ha 0))
  | succ n ih =>
    rw [leibniz,leibniz]
    apply (abs_add_le _ _).trans
    exact add_le_add (ih (fun j => ha (j+1)) hb) (ih ha (fun j => hb (j+1)))

def get (a : ℕ → (ℝ × ℝ) → ℝ) (p : ℝ × ℝ) := fun n => a n p

def mul (a b : ℕ → ℝ × ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) :=
  leibniz n (get a p) (get b p)

def combine (A B : ℕ → ℝ) := fun n => leibniz n A B

theorem derivative {d : ℝ × ℝ} {a b : ℕ → ℝ × ℝ → ℝ} (ha : Jet d a) (hb : Jet d b) :
    Jet d (mul a b) := by
  intro n p
  induction n generalizing a b with
  | zero =>
    have h0 : slice p d 0 = p := by simp [slice]
    simpa only [h0] using (ha 0 p).mul (hb 0 p)
  | succ n ih =>
    have ha' : Jet d (fun n => a (n+1)) := fun n => ha (n+1)
    have hb' : Jet d (fun n => b (n+1)) := fun n => hb (n+1)
    exact (ih ha' hb).add (ih ha hb')

theorem multiplied {a b : ℕ → ℝ × ℝ → ℝ} {A B : ℕ → ℝ}
    (ha : ∀ n p, |a n p| ≤ A n) (hb : ∀ n p, |b n p| ≤ B n) :
    ∀ n p, |mul a b n p| ≤ combine A B n :=
  fun n p => leibniz_bound n (fun j => ha j p) (fun j => hb j p)


def pull (f : ℕ → ℝ → ℝ) (X : ℝ × ℝ → ℝ) (d : ℝ × ℝ)
    (n : ℕ) (p : ℝ × ℝ) := (X d)^n * f n (X p)

theorem chain {f : ℕ → ℝ → ℝ} {X : ℝ × ℝ → ℝ} (d : ℝ × ℝ)
    (hX : ∀ p s, X (slice p d s) = X p + s * X d)
    (hf : ∀ n x, HasDerivAt (f n) (f (n+1) x) x) :
    Jet d (pull f X d) := by
  intro n p
  have hs := ((hasDerivAt_id' (0:ℝ)).mul_const (X d)).const_add (X p)
  have he := ((hf n (X p)).comp_of_eq 0 hs (by simp)).const_mul (X d ^ n)
  simp only [pull,hX]
  convert he using 1
  rw [pow_succ]
  ring

theorem pull_bound {f : ℕ → ℝ → ℝ} {X : ℝ × ℝ → ℝ} {d : ℝ × ℝ} {B : ℕ → ℝ}
    (hX : |X d| ≤ 1) (hf : ∀ n x, |f n x| ≤ B n) :
    ∀ n p, |pull f X d n p| ≤ B n := by
  intro n p
  rw [pull,abs_mul,abs_pow]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hX)).trans (hf _ _)

def W (J : Instance) (a : ℝ) (n : ℕ) (x : ℝ) :=
  SmoothMellin.E^[n] (SmoothMellin.weight J) (a*exp x)

theorem W_diff (J : Instance) {a : ℝ} (ha : 0 < a) (n : ℕ) (x : ℝ) :
    HasDerivAt (W J a n) (W J a (n+1) x) x := by
  have h := (SmoothMellin.E_diff J n (mul_pos ha (Real.exp_pos x))).hasDerivAt
  have e := h.comp x ((Real.hasDerivAt_exp x).const_mul a)
  unfold W
  rw [Function.iterate_succ_apply']
  convert e using 1
  unfold SmoothMellin.E
  ring

theorem cutoff_diff (n : ℕ) (x : ℝ) :
    HasDerivAt (deriv^[n] cutoff) (deriv^[n+1] cutoff x) x := by
  rw [Function.iterate_succ_apply']
  exact ((contDiff_infty_iff_deriv.mp (cutoff_smooth n)).1 x).hasDerivAt


def profile (J : Instance) (a : ℝ) (X : ℝ × ℝ → ℝ) (d : ℝ × ℝ) :=
  mul (pull (fun n => deriv^[n] cutoff) X d) (pull (W J a) X d)

theorem profile_coeff (H : MellinBounds.Inputs)
    (J : Instance) (hk : 4 ≤ K J) {a : ℝ} (ha : 0 < a)
    {X : ℝ × ℝ → ℝ} {d : ℝ × ℝ} (hx : |X d| ≤ 1)
    {C : ℕ → ℝ} (hc : ∀ n x, |deriv^[n] cutoff x| ≤ C n) :
    ∀ n p, |profile J a X d n p| ≤ combine C amount n := by
  have hu : ∀ n x, |W J a n x| ≤ amount n :=
    fun n x => vertical H J hk n (mul_pos ha (Real.exp_pos x))
  exact multiplied (pull_bound hx hc) (pull_bound hx hu)

theorem profile_diff (J : Instance) {a : ℝ} (ha : 0 < a)
    {X : ℝ × ℝ → ℝ} {d : ℝ × ℝ} (h : ∀ p s, X (slice p d s) = X p + s * X d) :
    Jet d (profile J a X d) :=
  derivative (chain d h cutoff_diff) (chain d h (W_diff J ha))

theorem profile_zero (J : Instance) (a : ℝ) (X : ℝ × ℝ → ℝ) (d p : ℝ × ℝ) :
    profile J a X d 0 p =
      bump (exp (X p)) * exp (X p / 2) * SmoothMellin.weight J (a * exp (X p)) := by
  simp [profile,mul,get,leibniz,pull,cutoff,W]


def product (J L : Instance) (u : ℕ) (b : ℤ × ℤ) (d : ℝ × ℝ) :=
  mul (profile J (u*scale b.1) Prod.fst d) (profile L (scale b.2) Prod.snd d)

theorem product_zero (J L : Instance) {u : ℕ} (hu : 0 < u) (b : ℤ × ℤ) (d p : ℝ × ℝ) :
    (product J L u b d 0 p : ℂ) = window J L u b p := by
  have hm := scale_pos b.1
  have hn := scale_pos b.2
  have he (m : ℤ) (t : ℝ) : DoublePoisson.Dyadic.cut m (scale m * exp t) = bump (exp t) := by
    unfold DoublePoisson.Dyadic.cut
    rw [mul_div_cancel_left₀ _ (scale_pos m).ne']
  have hc : exp (center p) = exp (p.1/2) * exp (p.2/2) := by
    rw [center,add_div,Real.exp_add]
  simp only [product,mul,leibniz,get,profile_zero,window,DoublePoisson.Dyadic.box,he,hc]
  rw [Kernel.vr_eq J (by positivity : 0 < u * (scale b.1 * exp p.1)),
    Kernel.vr_eq L (by positivity : 0 < scale b.2 * exp p.2),← mul_assoc (u:ℝ)]
  congr 1
  ring


theorem product_diff (J L : Instance) {u : ℕ} (hu : 0 < u) (b : ℤ × ℤ) (d : ℝ × ℝ) :
    Jet d (product J L u b d) :=
  derivative (profile_diff J (mul_pos (Nat.cast_pos.mpr hu) (scale_pos b.1))
    (X := Prod.fst) (fun _ _ => rfl))
    (profile_diff L (scale_pos b.2) (X := Prod.snd) (fun _ _ => rfl))

theorem product_coeff (H : MellinBounds.Inputs) (J L : Instance)
    (hj : 4 ≤ K J) (hl : 4 ≤ K L) {u : ℕ} (hu : 0 < u)
    (b : ℤ × ℤ) {d : ℝ × ℝ} (hd : vector d)
    {C : ℕ → ℝ} (hc : ∀ n x, |deriv^[n] cutoff x| ≤ C n) :
    ∀ n p, |product J L u b d n p| ≤ combine (combine C amount) (combine C amount) n := by
  have hx : |d.1| ≤ 1 := by rcases hd with rfl|rfl|rfl <;> norm_num
  have hy : |d.2| ≤ 1 := by rcases hd with rfl|rfl|rfl <;> norm_num
  exact multiplied (profile_coeff H J hj (mul_pos (Nat.cast_pos.mpr hu) (scale_pos b.1))
    (X := Prod.fst) (d := d) hx hc)
    (profile_coeff H L hl (scale_pos b.2) (X := Prod.snd) (d := d) hy hc)

end Amplitude

/-- One sequence of directional derivative constants suffices for every
frequency, scale, twist and weight at least four. -/
theorem amplitudes (H : MellinBounds.Inputs) :
    ∃ D₀ : ℕ → ℝ, ∀ J L : Instance, 4 ≤ K J → K J = K L →
      ∀ u : ℕ, 0 < u → ∀ b, amplitude (window J L u b) D₀ := by
  obtain ⟨C,hc⟩ := Amplitude.cutoff_bounds
  let D := Amplitude.combine C Amplitude.amount
  refine ⟨Amplitude.combine D D,?_⟩
  intro J L hk he u hu b
  refine ⟨window_band J L u b,?_⟩
  intro d hd
  refine ⟨fun n p => (Amplitude.product J L u b d n p : ℂ),
    funext (Amplitude.product_zero J L hu b d),?_,?_⟩
  · intro n p
    exact (Amplitude.product_diff J L hu b d n p).ofReal_comp
  · intro n p
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact Amplitude.product_coeff H J L hk (hk.trans_eq he) hu b hd hc n p

end QuadraticTwists.Frequency
