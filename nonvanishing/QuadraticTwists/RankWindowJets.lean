import QuadraticTwists.RankAmplitude
import QuadraticTwists.WindowJets

/-! # Mixed derivatives of the differentiated amplitude, §21.1

The differentiated amplitude separates into two real factors, one for
each logarithmic axis, so all mixed derivatives are products of the
one-variable jets.  The bounds are those of `RankAmplitude`, uniform on
boxes of bounded logarithmic size.
-/
noncomputable section
namespace QuadraticTwists.Frequency.Rank
open Real Filter Topology Arithmetic
open Arithmetic.Sieve (K)
open Arithmetic.MellinBounds (ell)
open Arithmetic.Joint.LogTilt.RankProfile (T)
open DoublePoisson.Dyadic (scale scale_pos bump bump_support)
open Amplitude (cutoff combine)

namespace Amp

/-- The jets of the differentiated amplitude along one axis. -/
def axis (J : Instance) (j : ℕ) (a : ℝ) (i : ℕ) (x : ℝ) :=
  profile J j a Prod.fst (1,0) i (x,0)

theorem axis_zero (J : Instance) (j : ℕ) (a x : ℝ) :
    axis J j a 0 x = bump (exp x) * exp (x/2) * RankKernel.V J j (a * exp x) :=
  profile_zero _ _ _ _ _ _

theorem axis_diff (J : Instance) (hT : 1 ≤ T J) (j : ℕ) {a : ℝ} (ha : 0 < a)
    (n : ℕ) (x : ℝ) : HasDerivAt (axis J j a n) (axis J j a (n+1) x) x := by
  have hd := profile_diff J hT j ha (X := Prod.fst) (d := (1,0)) (fun _ _ => rfl) n (x,0)
  have hl := (hasDerivAt_id' x).sub_const x
  have hm := hd.comp_of_eq x hl (sub_self _).symm
  simpa only [slice,Function.comp_def,mul_zero,add_zero,mul_one,add_sub_cancel,
    add_sub_cancel_left,add_sub_cancel_right,
    show ∀ s : ℝ, x+(s-x) = s from fun s => by ring] using hm

theorem axis_cont (J : Instance) (hT : 1 ≤ T J) (j : ℕ) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Continuous (axis J j a n) :=
  continuous_iff_continuousAt.mpr (fun x => (axis_diff J hT j ha n x).continuousAt)

theorem axis_supp (J : Instance) (hT : 1 ≤ T J) (j : ℕ) {a : ℝ} (ha : 0 < a) (n : ℕ)
    (x : ℝ) (hx : axis J j a n x ≠ 0) : 1/2 ≤ exp x ∧ exp x ≤ 2 := by
  induction n generalizing x with
  | zero =>
    rw [axis_zero] at hx
    obtain ⟨hl,hr⟩ := bump_support (left_ne_zero_of_mul (left_ne_zero_of_mul hx))
    exact ⟨hl.le,hr.le⟩
  | succ n ih =>
    by_contra h
    have hh : ∀ᶠ y in 𝓝 x, exp y ∉ Set.Icc ((1:ℝ)/2) 2 :=
      Real.continuous_exp.continuousAt (isClosed_Icc.isOpen_compl.mem_nhds h)
    have he : axis J j a n =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [hh] with y hy
      by_contra h'
      exact hy (ih y h')
    exact hx ((axis_diff J hT j ha n x).unique
      ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq he))

theorem axis_bound (J : Instance) (hT : 1 ≤ T J) (j : ℕ) {a : ℝ} (ha : 0 < a)
    {A : ℝ} (hlog : |Real.log a| ≤ A * T J) {C : ℕ → ℝ}
    (hC : ∀ (d : ℕ) (y : ℝ), 0 < y →
      |Arithmetic.SmoothMellin.E^[d] (RankKernel.V J j) y| ≤ C d * Real.exp (|Real.log y| / T J))
    (hC0 : ∀ n, 0 ≤ C n) {Cut : ℕ → ℝ} (hcut : ∀ n x, |deriv^[n] cutoff x| ≤ Cut n)
    (hcut0 : ∀ n, 0 ≤ Cut n) (i : ℕ) (x : ℝ) :
    |axis J j a i x| ≤ combine Cut (fun n => C n * Real.exp (A + Real.log 2)) i :=
  profile_coeff J hT j ha hlog hC hC0 hcut hcut0 (X := Prod.fst) (d := (1,0))
    (by norm_num) i (x,0)

/-- The separated form of the differentiated amplitude. -/
def separated (J : Instance) (j l u : ℕ) (b : ℤ × ℤ) (i k : ℕ) (p : ℝ × ℝ) :=
  ((axis J j ((u:ℝ)*scale b.1) i p.1 * axis J l (scale b.2) k p.2 : ℝ):ℂ)

theorem separated_zero (J : Instance) (j l : ℕ) {u : ℕ} (hu : 0 < u) (b : ℤ × ℤ) :
    separated J j l u b 0 0 = window J j l u b := by
  funext p
  rw [← product_zero J j l hu b (1,0) p]
  simp only [product,Amplitude.mul,Amplitude.leibniz,Amplitude.get,profile_zero,
    separated,axis_zero]

theorem separated_dx (J : Instance) (hT : 1 ≤ T J) (j l : ℕ) {u : ℕ} (hu : 0 < u)
    (b : ℤ × ℤ) (i k : ℕ) (p : ℝ × ℝ) :
    HasDerivAt (fun s => separated J j l u b i k (slice p (1,0) s))
      (separated J j l u b (i+1) k p) 0 := by
  have hd := (axis_diff J hT j (mul_pos (Nat.cast_pos.mpr hu) (scale_pos b.1)) i
    p.1).comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_add p.1) (add_zero _).symm
  simpa only [separated,slice,Function.comp_def,mul_one,mul_zero,add_zero] using
    (hd.mul_const (axis J l (scale b.2) k p.2)).ofReal_comp

theorem separated_dy (J : Instance) (hT : 1 ≤ T J) (j l u : ℕ) (b : ℤ × ℤ)
    (i k : ℕ) (p : ℝ × ℝ) :
    HasDerivAt (fun s => separated J j l u b i k (slice p (0,1) s))
      (separated J j l u b i (k+1) p) 0 := by
  have hd := (axis_diff J hT l (scale_pos b.2) k p.2).comp_of_eq 0
    ((hasDerivAt_id' (0:ℝ)).const_add p.2) (add_zero _).symm
  simpa only [separated,slice,Function.comp_def,mul_one,mul_zero,add_zero] using
    (hd.const_mul (axis J j ((u:ℝ)*scale b.1) i p.1)).ofReal_comp

end Amp

open Amp

/-- **All mixed derivatives of the differentiated amplitude are bounded
by one array of constants.** -/
theorem window_jets (st : DiffTrace.StirlingRatio) (hgs : DiffTrace.GaussianShift)
    (j l : ℕ) (A : ℝ) :
    ∃ (D : ℕ → ℕ → ℝ) (K₀ : ℝ), ∀ J : Instance, K₀ ≤ K J → 1 ≤ T J →
      T J = Real.log (K J * (J.D.q:ℝ)) → 2 ≤ ell J →
      ∀ u : ℕ, 0 < u → ∀ b : ℤ × ℤ, |Real.log ((u:ℝ) * scale b.1)| ≤ A * T J →
        |Real.log (scale b.2)| ≤ A * T J →
        Nonempty (Jets (window J j l u b) D) := by
  obtain ⟨Cut,hcut⟩ := Amplitude.cutoff_bounds
  obtain ⟨Cj,Kj,hCj,hj⟩ := DiffTrace.RankWeight.V_jets st hgs j
  obtain ⟨Cl,Kl,hCl,hl⟩ := DiffTrace.RankWeight.V_jets st hgs l
  have hcut0 : ∀ n, 0 ≤ Cut n := fun n => (abs_nonneg _).trans (hcut n 0)
  refine ⟨fun i k => combine Cut (fun n => Cj n * Real.exp (A + Real.log 2)) i *
      combine Cut (fun n => Cl n * Real.exp (A + Real.log 2)) k,max Kj Kl,?_⟩
  intro J hk hT hTe hell u hu b hb1 hb2
  obtain ⟨ha,hb⟩ := max_le_iff.mp hk
  have hm := mul_pos (Nat.cast_pos.mpr hu : 0 < (u:ℝ)) (scale_pos b.1)
  have hn := scale_pos b.2
  refine ⟨⟨separated J j l u b,separated_zero J j l hu b,?_,?_,
    separated_dx J hT j l hu b,separated_dy J hT j l u b,?_⟩⟩
  · intro i k
    exact Complex.continuous_ofReal.comp
      (((axis_cont J hT j hm i).comp continuous_fst).mul
        ((axis_cont J hT l hn k).comp continuous_snd))
  · intro i k p hp
    rw [separated,Complex.ofReal_ne_zero] at hp
    exact ⟨(axis_supp J hT j hm i p.1 (left_ne_zero_of_mul hp)).1,
      (axis_supp J hT j hm i p.1 (left_ne_zero_of_mul hp)).2,
      axis_supp J hT l hn k p.2 (right_ne_zero_of_mul hp)⟩
  · intro i k p
    rw [separated,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    have hx := axis_bound J hT j hm hb1 (hj J ha hT hTe hell) hCj hcut hcut0 i p.1
    have hy := axis_bound J hT l hn hb2 (hl J hb hT hTe hell) hCl hcut hcut0 k p.2
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

end QuadraticTwists.Frequency.Rank
