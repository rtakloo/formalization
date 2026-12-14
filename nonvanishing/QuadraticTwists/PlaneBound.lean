import QuadraticTwists.Transition
import QuadraticTwists.Jets

/-! # Exponential multiples of a family of mixed derivatives -/
noncomputable section
namespace QuadraticTwists.Frequency.Plane
open Real MeasureTheory Set
open scoped Classical
abbrev Test := ℝ × ℝ → ℂ

def factor (a b : ℝ) (p : ℝ × ℝ) := exp (a*p.1+b*p.2)
def scale (a b : ℝ) (W : Test) : Test := fun p => (factor a b p:ℂ)*W p
def diff (a b d : ℝ) (W W' : Test) : Test := fun p =>
  (d:ℂ)*scale a b W p + scale a b W' p

theorem scale_cont {W : Test} (a b : ℝ) (h : Continuous W) : Continuous (scale a b W) := by
  have hc : Continuous (factor a b) := by unfold factor; fun_prop
  exact (Complex.continuous_ofReal.comp hc).mul h

theorem scale_compact {W : Test} (a b : ℝ) (h : HasCompactSupport W) :
    HasCompactSupport (scale a b W) :=
  HasCompactSupport.of_support_subset_isCompact h (fun _ hp =>
    subset_tsupport _ (right_ne_zero_of_mul hp))

theorem diff_cont {W W' : Test} (a b d : ℝ) (h : Continuous W) (h' : Continuous W') :
    Continuous (diff a b d W W') :=
  (continuous_const.mul (scale_cont a b h)).add (scale_cont a b h')

theorem diff_compact {W W' : Test} (a b d : ℝ) (h : HasCompactSupport W)
    (h' : HasCompactSupport W') : HasCompactSupport (diff a b d W W') :=
  ((scale_compact a b h).mul_left).add (scale_compact a b h')

theorem scale_diff {W W' : Test} (a b : ℝ) (d : ℝ × ℝ)
    (hw : ∀ p, HasDerivAt (fun s => W (slice p d s)) (W' p) 0) (p : ℝ × ℝ) :
    HasDerivAt (fun s => scale a b W (slice p d s))
      (diff a b (a*d.1+b*d.2) W W' p) 0 := by
  have hr : HasDerivAt (fun s => factor a b (slice p d s))
      (factor a b p * (a*d.1+b*d.2)) 0 := by
    have h := (((((hasDerivAt_id' (0:ℝ)).mul_const d.1).const_add p.1).const_mul a).add
      ((((hasDerivAt_id' (0:ℝ)).mul_const d.2).const_add p.2).const_mul b)).exp
    simpa only [factor,slice,zero_mul,add_zero,one_mul] using h
  convert (hr.ofReal_comp.mul (hw p)) using 1
  simp only [diff,scale,show slice p d 0 = p by simp [slice],Complex.ofReal_mul]
  ring

variable {W : Test} {D : ℕ → ℕ → ℝ}

theorem compact (u : Jets W D) (i j : ℕ) : HasCompactSupport (u.f i j) :=
  HasCompactSupport.of_support_subset_isCompact Transition.compact
    (fun p hp => Transition.in_square (u.supp i j p hp))

def cost (a b s : ℝ) :=
  ∫ p, Transition.square.indicator (fun p => factor a b p * |s|) p

theorem basic (u : Jets W D) (a b : ℝ) (i j : ℕ) (φ : ℝ × ℝ → ℝ) :
    ‖oscillate (scale a b (u.f i j)) φ‖ ≤ cost a b (D i j) := by
  have hc : Continuous (fun p => factor a b p * |D i j|) := by unfold factor; fun_prop
  have hi := (integrable_indicator_iff Transition.compact.measurableSet).mpr
    (hc.continuousOn.integrableOn_compact Transition.compact (μ:=volume))
  apply norm_integral_le_of_norm_le hi
  filter_upwards with p
  simp only [norm_mul,Saddle.wave_norm,mul_one,scale,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (show 0 < factor a b p by unfold factor; positivity)]
  by_cases hp : u.f i j p = 0
  · rw [hp,norm_zero,mul_zero]
    exact Set.indicator_nonneg (fun _ _ => by unfold factor; positivity) _
  rw [Set.indicator_of_mem (Transition.in_square (u.supp i j p hp))]
  exact mul_le_mul_of_nonneg_left ((u.bound i j p).trans (le_abs_self _))
    (by unfold factor; positivity)

end QuadraticTwists.Frequency.Plane
