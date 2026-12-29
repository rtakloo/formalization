import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! §27, the real phase in (27.9). Compute the three derivatives on
the open positive quadrant, where the translates at active places lie. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Phase
open Real Filter Topology

def phase (x y : ℝ) := arctan (√(x/y))
def along (x y : ℝ) := deriv (fun u => phase u y) x - deriv (phase x) y
def mixed (x y : ℝ) := deriv (fun v => deriv (fun u => along u v) x) y

theorem along_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    along x y = 1 / (2 * √x * √y) := by
  have hxy : x/y ≠ 0 := by positivity
  have h₁ := (((hasDerivAt_id' x).div_const y).sqrt hxy).arctan
  have h₂ := (((hasDerivAt_const y x).div (hasDerivAt_id' y) hy.ne').sqrt hxy).arctan
  unfold along phase
  rw [h₁.deriv,h₂.deriv]
  simp only [sq_sqrt (div_pos hx hy).le, sqrt_div hx.le]
  have hx' := Real.sq_sqrt hx.le
  have hy' := Real.sq_sqrt hy.le
  field_simp
  ring_nf
  simp only [hx',hy']
  ring

theorem first_shift {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    deriv (fun u => along u y) x = -1 / (4 * (√x)^3 * √y) := by
  have h := (hasDerivAt_const x (1:ℝ)).div ((((hasDerivAt_id' x).sqrt hx.ne').const_mul 2).mul_const (√y)) (by dsimp; positivity)
  have e : (fun u => along u y) =ᶠ[𝓝 x] (fun u => 1/(2*√u*√y)) :=
    (lt_mem_nhds hx).mono fun u hu => along_eq hu hy
  rw [e.deriv_eq,h.deriv]
  field_simp
  ring

theorem mixed_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    mixed x y = 1 / (8 * (√(x*y))^3) := by
  have h := (hasDerivAt_const y (-1:ℝ)).div (((hasDerivAt_id' y).sqrt hy.ne').const_mul (4*(√x)^3)) (by dsimp; positivity)
  have e : (fun v => deriv (fun u => along u v) x) =ᶠ[𝓝 y]
      (fun v => -1/(4*(√x)^3*√v)) :=
    (lt_mem_nhds hy).mono fun v hv => first_shift hx hv
  unfold mixed
  rw [e.deriv_eq,h.deriv,Real.sqrt_mul hx.le]
  field_simp
  ring

theorem mixed_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < mixed x y := by
  rw [mixed_eq hx hy]
  positivity

end QuadraticTwists.Hilbert.Phase
