import QuadraticTwists.Angular
import QuadraticTwists.RankKernel

/-! # Angular and radial coordinates for the differentiated kernel, §21.1

The passage to the angular variables uses the kernel only through the
Bessel factor and the two weights, so the differentiated kernel follows
the same route with its own weights in place of the undifferentiated
ones.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Angular.Rank
open Real Set MeasureTheory Saddle Angular
open Petersson (bessel order)
open Arithmetic.RankKernel (F V)
open Arithmetic.Joint.LogTilt.RankProfile (T)
open scoped ContDiff

/-- The radial amplitude of the differentiated kernel. -/
def amp (J : Instance) (j l u : ℕ) (W : ℝ × ℝ → ℂ) (M N w z : ℝ) :=
  W (X M w z,Y N w z) *
    ((V J j (u * X M w z) * V J l (Y N w z) : ℝ):ℂ)

def original (J : Instance) (j l u v c q : ℕ) (W : ℝ × ℝ → ℂ) (a b : ℤ)
    (p : ℝ × ℝ) :=
  W p * F J j l u v c p * character c q a b p.1 p.2

theorem pointwise (J : Instance) (j l u : ℕ) {v : ℕ} (hv : 0 < v) (c q : ℕ)
    (W : ℝ × ℝ → ℂ) (a b : ℤ) {M N w : ℝ} (hm : 0 < M) (hn : 0 < N)
    (hw : 0 < w) (z : ℝ) :
    jac M N w • original J j l u v c q W a b (X M w z,Y N w z) =
      ((√(M*N)/π:ℝ):ℂ) * amp J j l u W M N w z *
        ∫ t in -π..π, wave (phase (order J) v c q a b M N w z t) := by
  have hx : 0 < X M w z := by unfold X; positivity
  have hy : 0 < Y N w z := by unfold Y; positivity
  have he := bessel_scale hm hn hw (Nat.cast_pos.mpr hv) z c
  simp_rw [phase_split]
  rw [intervalIntegral.integral_const_mul,full_angle,← he]
  unfold original F amp
  dsimp only
  rw [if_pos ⟨hx,hy⟩,Complex.real_smul]
  have hj : (jac M N w:ℂ) = (2:ℂ)*√(M*N)*√(X M w z * Y N w z) := by
    exact_mod_cast (div_eq_iff (by positivity)).mp (jac_scale hm hn hw z)
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hr : (√(X M w z * Y N w z):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hr₁ : (√(X M w z):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hr₂ : (√(Y N w z):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [hj]
  push_cast
  field_simp
  ring

/-- **The retained differentiated integral in angular coordinates.** -/
theorem transform_angular (J : Instance) (hT : 1 ≤ T J) (j l : ℕ) {u v : ℕ}
    (hu : 0 < u) (hv : 0 < v) (c q : ℕ) (W : ℝ × ℝ → ℂ) (hw : ContDiff ℝ ∞ W)
    (hc : HasCompactSupport W) (hs : tsupport W ⊆ {p | 0 < p.1 ∧ 0 < p.2})
    (a b : ℤ) {M N : ℝ} (hm : 0 < M) (hn : 0 < N) :
    DoublePoisson.transform (c*q) (fun p => W p * F J j l u v c p) (a,b) =
      ((√(M*N)/π:ℝ):ℂ) * ∫ z : ℝ, ∫ w in Ioi (0:ℝ),
        amp J j l u W M N w z *
          ∫ t in -π..π, wave (phase (order J) v c q a b M N w z t) := by
  obtain ⟨hs',hc',_⟩ := Arithmetic.RankKernel.smooth_cut J hT j l hu hv c W hw hc hs
  let g := original J j l u v c q W a b
  have hg : Continuous g := by
    have ht : Continuous (fun p : ℝ × ℝ => character c q a b p.1 p.2) := by
      unfold character
      fun_prop
    exact hs'.continuous.mul ht
  have hc'' : HasCompactSupport g := hc'.mul_right
  have he : DoublePoisson.transform (c*q) (fun p => W p * F J j l u v c p) (a,b) =
      ∫ x in Ioi (0:ℝ), ∫ y in Ioi (0:ℝ), g (x,y) := by
    have he (x : ℝ) : (∫ y, g (x,y)) =
        (Ioi (0:ℝ)).indicator (fun x => ∫ y in Ioi (0:ℝ), g (x,y)) x := by
      by_cases h : 0 < x
      · have hf : (fun y => g (x,y)) = (Ioi (0:ℝ)).indicator (fun y => g (x,y)) := by
          funext y
          by_cases hy : 0 < y <;> simp [g,original,F,h,hy,Set.indicator]
        rw [indicator_of_mem (show x ∈ Ioi (0:ℝ) from h)]
        exact (congrArg (fun f : ℝ → ℂ => ∫ y, f y) hf).trans
          (integral_indicator measurableSet_Ioi)
      · simp [g,original,F,h,Set.indicator]
    change (∫ x : ℝ, ∫ y, g (x,y)) = _
    simp_rw [he]
    rw [integral_indicator measurableSet_Ioi]
  rw [he,radial hm hn g hg.measurable (hg.integrable_of_hasCompactSupport hc''),
    ← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  dsimp only
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun w h => ?_
  dsimp only
  rw [← mul_assoc ((√(M*N)/π:ℝ):ℂ)]
  exact pointwise J j l u hv c q W a b hm hn h z

end QuadraticTwists.Arithmetic.Angular.Rank
