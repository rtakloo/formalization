import QuadraticTwists.Jets
import QuadraticTwists.Amplitude

/-! # Uniform mixed derivatives on logarithmic boxes
The dyadic complex amplitude separates as two real factors. Take
derivatives along the corresponding axes independently. -/
noncomputable section
namespace QuadraticTwists.Frequency
open Real Filter Topology Arithmetic
open Arithmetic.Sieve (K)
open DoublePoisson.Dyadic (scale scale_pos bump cut box bump_support)

namespace Amplitude

def axis (J : Instance) (a : ℝ) (i : ℕ) (x : ℝ) :=
  profile J a Prod.fst (1,0) i (x,0)

theorem axis_zero (J : Instance) (a x : ℝ) :
    axis J a 0 x = bump (exp x) * exp (x/2) * SmoothMellin.weight J (a * exp x) :=
  profile_zero _ _ _ _ _

theorem axis_diff (J : Instance) {a : ℝ} (ha : 0 < a) (n : ℕ) (x : ℝ) :
    HasDerivAt (axis J a n) (axis J a (n+1) x) x := by
  have hd := profile_diff J ha (X:=Prod.fst) (d:=(1,0)) (fun _ _ => rfl) n (x,0)
  have hl := (hasDerivAt_id' x).sub_const x
  have hm := hd.comp_of_eq x hl (sub_self _).symm
  simpa only [slice,Function.comp_def,mul_zero,add_zero,mul_one,add_sub_cancel,add_sub_cancel_left,
    add_sub_cancel_right,show ∀ s : ℝ, x+(s-x) = s from fun s => by ring] using hm

theorem axis_cont (J : Instance) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Continuous (axis J a n) :=
  continuous_iff_continuousAt.mpr (fun x => (axis_diff J ha n x).continuousAt)

theorem axis_supp (J : Instance) {a : ℝ} (ha : 0 < a) (n : ℕ) (x : ℝ)
    (hx : axis J a n x ≠ 0) : 1/2 ≤ exp x ∧ exp x ≤ 2 := by
  induction n generalizing x with
  | zero =>
    rw [axis_zero] at hx
    obtain ⟨hl,hr⟩ := bump_support (left_ne_zero_of_mul (left_ne_zero_of_mul hx))
    exact ⟨hl.le,hr.le⟩
  | succ n ih =>
    by_contra h
    have hh : ∀ᶠ y in 𝓝 x, exp y ∉ Set.Icc ((1:ℝ)/2) 2 :=
      Real.continuous_exp.continuousAt (isClosed_Icc.isOpen_compl.mem_nhds h)
    have he : axis J a n =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [hh] with y hy
      by_contra h'
      exact hy (ih y h')
    exact hx ((axis_diff J ha n x).unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq he))

theorem axis_bound (H : MellinBounds.Inputs) (J : Instance)
    (hk : 4 ≤ K J) {a : ℝ} (ha : 0 < a) {C : ℕ → ℝ}
    (hc : ∀ n x, |deriv^[n] cutoff x| ≤ C n) (i : ℕ) (x : ℝ) :
    |axis J a i x| ≤ combine C amount i :=
  profile_coeff H J hk ha (X:=Prod.fst) (d:=(1,0)) (by norm_num) hc i (x,0)

def separated (J L : Instance) (u : ℕ) (b : ℤ × ℤ) (i j : ℕ) (p : ℝ × ℝ) :=
  ((axis J (u*scale b.1) i p.1 * axis L (scale b.2) j p.2:ℝ):ℂ)

theorem separated_zero (J L : Instance) {u : ℕ} (hu : 0 < u) (b : ℤ × ℤ) :
    separated J L u b 0 0 = window J L u b := by
  funext p
  rw [← product_zero J L hu b (1,0) p]
  simp only [product,mul,leibniz,get,profile_zero,separated,axis_zero]

theorem separated_dx (J L : Instance) {u : ℕ} (hu : 0 < u) (b : ℤ × ℤ)
    (i j : ℕ) (p : ℝ × ℝ) :
    HasDerivAt (fun s => separated J L u b i j (slice p (1,0) s))
      (separated J L u b (i+1) j p) 0 := by
  have hd := (axis_diff J (mul_pos (Nat.cast_pos.mpr hu) (scale_pos b.1)) i p.1).comp_of_eq 0
    ((hasDerivAt_id' (0:ℝ)).const_add p.1) (add_zero _).symm
  simpa only [separated,slice,Function.comp_def,mul_one,mul_zero,add_zero] using
    (hd.mul_const (axis L (scale b.2) j p.2)).ofReal_comp

theorem separated_dy (J L : Instance) (u : ℕ) (b : ℤ × ℤ)
    (i j : ℕ) (p : ℝ × ℝ) :
    HasDerivAt (fun s => separated J L u b i j (slice p (0,1) s))
      (separated J L u b i (j+1) p) 0 := by
  have hd := (axis_diff L (scale_pos b.2) j p.2).comp_of_eq 0
    ((hasDerivAt_id' (0:ℝ)).const_add p.2) (add_zero _).symm
  simpa only [separated,slice,Function.comp_def,mul_one,mul_zero,add_zero] using
    (hd.const_mul (axis J (u*scale b.1) i p.1)).ofReal_comp

end Amplitude

open Amplitude

theorem window_jets (H : MellinBounds.Inputs) :
    ∃ D : ℕ → ℕ → ℝ, ∀ J L : Instance, 4 ≤ K J → K J = K L →
      ∀ u : ℕ, 0 < u → ∀ b, Nonempty (Jets (window J L u b) D) := by
  obtain ⟨C,hc⟩ := cutoff_bounds
  let T := combine C amount
  refine ⟨fun i j => T i*T j,?_⟩
  intro J L hk he u hu b
  have hm := mul_pos (Nat.cast_pos.mpr hu : 0 < (u:ℝ)) (scale_pos b.1)
  have hn := scale_pos b.2
  refine ⟨⟨separated J L u b,separated_zero J L hu b,?_,?_,
    separated_dx J L hu b,separated_dy J L u b,?_⟩⟩
  · intro i j
    exact Complex.continuous_ofReal.comp (((axis_cont J hm i).comp continuous_fst).mul
      ((axis_cont L hn j).comp continuous_snd))
  · intro i j p hp
    rw [separated,Complex.ofReal_ne_zero] at hp
    exact ⟨(axis_supp J hm i p.1 (left_ne_zero_of_mul hp)).1,
      (axis_supp J hm i p.1 (left_ne_zero_of_mul hp)).2,
      axis_supp L hn j p.2 (right_ne_zero_of_mul hp)⟩
  · intro i j p
    rw [separated,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    have hx := axis_bound H J hk hm hc i p.1
    have hy := axis_bound H L (hk.trans_eq he) hn hc j p.2
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

end QuadraticTwists.Frequency
