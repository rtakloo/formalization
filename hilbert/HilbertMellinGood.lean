import HilbertWhittakerCoefficient

/-! §24. Unramified Mellin factors for the good Whittaker functions
of the coefficient formula. Relative inputs are the unramified
calculation and the convergent partial Euler product in the right
half-plane (Cogdell, Lectures on Integral Representations of
L-functions, §1.2). The determinant condition is the trivial central
character normalization. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
attribute [local instance] localMeas localBorel localProper hHaar

def goodMellin (w : FinitePlace F) (Ww : LocalPGL (fieldAt w) → ℂ)
    (ν : Measure (fieldAt w)) (s : ℂ) : ℂ :=
  ∫ y, (if hy : y ≠ 0 then Ww (shiftAt w y hy) * (‖y‖ : ℂ) ^ s else 0) ∂ν

def goodEuler (w : FinitePlace F) (α β u : ℂ) : ℂ :=
  (1 - α * (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ) ^ (-u))⁻¹ *
  (1 - β * (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ) ^ (-u))⁻¹

variable (E : Finset (FinitePlace F))
variable (W : ∀ w : FinitePlace F, LocalPGL (fieldAt w) → ℂ)
    (ν : ∀ w : {w : FinitePlace F // w ∉ E}, Measure (fieldAt w.val)) (α β : {w : FinitePlace F // w ∉ E} → ℂ) (B : ℝ)
    (hlocal : ∀ w : {w : FinitePlace F // w ∉ E}, ∀ u : ℂ, B < u.re →
      goodMellin w.val (W w.val) (ν w) (u - 1/2) = goodEuler w.val (α w) (β w) u)
    (det : ∀ w, α w * β w = 1)
include hlocal det

theorem goodMellin_reciprocal (w : {w : FinitePlace F // w ∉ E}) (u : ℂ) (hu : B < u.re) :
    goodMellin w.val (W w.val) (ν w) (u - 1/2) = goodEuler w.val (α w) (α w)⁻¹ u := by
  rw [hlocal w u hu,inv_eq_of_mul_eq_one_right (det w)]

theorem goodMellin_shift (w : {w : FinitePlace F // w ∉ E}) (s : ℂ) (hs : B < s.re + 1/2) :
    goodMellin w.val (W w.val) (ν w) s = goodEuler w.val (α w) (α w)⁻¹ (s + 1/2) := by
  have hu : B < (s + 1/2 : ℂ).re := by simpa using hs
  simpa only [add_sub_cancel_right] using
    goodMellin_reciprocal E W ν α β B hlocal det w (s + 1/2) hu

theorem goodMellin_hasProd (Lfin : ℂ → ℂ)
    (hprod : ∀ u : ℂ, B < u.re →
      HasProd (fun w : {w : FinitePlace F // w ∉ E} => goodEuler w.val (α w) (α w)⁻¹ u) (Lfin u))
    (s : ℂ) (hs : B < s.re + 1/2) :
    HasProd (fun w : {w : FinitePlace F // w ∉ E} => goodMellin w.val (W w.val) (ν w) s) (Lfin (s + 1/2)) := by
  have he := funext (fun w : {w : FinitePlace F // w ∉ E} => goodMellin_shift E W ν α β B hlocal det w s hs)
  rw [he]
  exact hprod _ (by simpa using hs)

end QuadraticTwists.Hilbert.Hecke
