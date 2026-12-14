import QuadraticTwists.Saddle
import Mathlib.MeasureTheory.Integral.Prod

/-! # The radial transform and its Fourier integral in §6 -/
noncomputable section
namespace QuadraticTwists.Active
open MeasureTheory Real Set

def radial (f : ℝ → ℝ → ℂ) (σ U w : ℝ) :=
  ∫ h : ℝ, f w h * Saddle.wave (-σ*U*w*h^2)

def fourier (g : ℝ → ℂ) (s : ℝ) :=
  ∫ w : ℝ, g w * Saddle.wave (w*s)

variable {f : ℝ → ℝ → ℂ} {R : ℝ}

theorem radial_support (hs : ∀ w h, f w h ≠ 0 → 1/2 ≤ w ∧ w ≤ 2 ∧ |h| ≤ R)
    (σ U : ℝ) {w : ℝ} (hw : radial f σ U w ≠ 0) : 1/2 ≤ w ∧ w ≤ 2 := by
  by_contra hn
  have hz (h : ℝ) : f w h = 0 := by
    by_contra hh
    exact hn ⟨(hs w h hh).1,(hs w h hh).2.1⟩
  exact hw (by simp [radial,hz])

theorem radial_compact (hs : ∀ w h, f w h ≠ 0 → 1/2 ≤ w ∧ w ≤ 2 ∧ |h| ≤ R)
    (σ U : ℝ) : HasCompactSupport (radial f σ U) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a:=(1/2:ℝ)) (b:=2)) (fun _ hw => radial_support hs σ U hw)

theorem radial_continuous (hf : Continuous (Function.uncurry f))
    (hs : ∀ w h, f w h ≠ 0 → 1/2 ≤ w ∧ w ≤ 2 ∧ |h| ≤ R) (σ U : ℝ) :
    Continuous (radial f σ U) := by
  let F := fun w h => f w h * Saddle.wave (-σ*U*w*h^2)
  have hF : Continuous (Function.uncurry F) := hf.mul (by unfold Saddle.wave; fun_prop)
  have he : radial f σ U = (fun w => ∫ h in Icc (-R) R, F w h) := by
    funext w
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun h hh => ?_)).symm
    have hz : f w h = 0 := by_contra fun hn => hh (abs_le.mp (hs w h hn).2.2)
    simp [F,hz]
  rw [he]
  exact continuous_parametric_integral_of_continuous hF isCompact_Icc

theorem radial_integrable (hf : Continuous (Function.uncurry f))
    (hs : ∀ w h, f w h ≠ 0 → 1/2 ≤ w ∧ w ≤ 2 ∧ |h| ≤ R) (σ U : ℝ) :
    Integrable (radial f σ U) :=
  (radial_continuous hf hs σ U).integrable_of_hasCompactSupport (radial_compact hs σ U)

theorem fourier_continuous {g : ℝ → ℂ} (hg : Integrable g) : Continuous (fourier g) := by
  refine continuous_of_dominated (F:=fun s w => g w * Saddle.wave (w*s))
    (bound:=fun w => ‖g w‖) ?_ ?_ hg.norm ?_
  · intro s
    exact hg.aestronglyMeasurable.mul
      ((show Continuous (fun w => Saddle.wave (w*s)) by unfold Saddle.wave; fun_prop).aestronglyMeasurable)
  · intro s
    filter_upwards with w
    simp [norm_mul,Saddle.wave_norm]
  · filter_upwards with w
    unfold Saddle.wave
    fun_prop

theorem fourier_radial_continuous (hf : Continuous (Function.uncurry f))
    (hs : ∀ w h, f w h ≠ 0 → 1/2 ≤ w ∧ w ≤ 2 ∧ |h| ≤ R) (σ U : ℝ) :
    Continuous (fourier (radial f σ U)) :=
  fourier_continuous (radial_integrable hf hs σ U)

def SmoothFamily (f : ℝ → ℝ → ℂ) (D : ℕ → ℕ → ℝ) (R : ℝ) : Prop :=
  ∃ F : ℕ → ℕ → ℝ → ℝ → ℂ, F 0 0 = f ∧
    (∀ i j, Continuous (Function.uncurry (F i j))) ∧
    (∀ i j w h, F i j w h ≠ 0 → (1/2:ℝ) ≤ w ∧ w ≤ 2 ∧ |h| ≤ R) ∧
    (∀ i j w h, HasDerivAt (fun x => F i j x h) (F (i+1) j w h) w) ∧
    (∀ i j w h, HasDerivAt (F i j w) (F i (j+1) w h) h) ∧
    (∀ i j w h, ‖F i j w h‖ ≤ D i j)

/-- The normalized negative transform in the variable h. -/
def hat (g : ℝ → ℂ) (s : ℝ) := ((2*π:ℝ):ℂ)⁻¹ * fourier g (-s)

def Rapid (f : ℝ → ℝ → ℂ) (P : ℕ → ℕ → ℝ) : Prop :=
  ∃ G : ℕ → ℝ → ℝ → ℂ, G 0 = (fun w => hat (f w)) ∧
    (∀ n, Continuous (Function.uncurry (G n))) ∧
    (∀ n w y, G n w y ≠ 0 → (1/2:ℝ) ≤ w ∧ w ≤ 2) ∧
    (∀ n w y, HasDerivAt (fun x => G n x y) (G (n+1) w y) w) ∧
    (∀ n m w y, ‖G n w y‖ * (1+|y|)^m ≤ P n m)

end QuadraticTwists.Active
