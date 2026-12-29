import HilbertLocalParts

/-! §27. Apply the local rule to the actual phase on a positive rectangle. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Phase
open Real Set MeasureTheory Oscillation
open scoped ContDiff

theorem smooth_shift {g : ℝ → ℝ → ℝ} {x s h j U V : ℝ} (k : ℝ)
    (hg : ∀ a b : ℝ, 0 < a → 0 < b → ContDiffAt ℝ ∞ (g a) b)
    (hu : 0 < U) (hv : 0 < V)
    (hx : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, x+t*h+u*j ∈ Icc (U/4) (4*U))
    (hy : ∀ t ∈ Icc (0:ℝ) 1, V*s-t*h ∈ Icc (V/4) (4*V)) :
    ContDiffAt ℝ ∞ (fun v => k * diff g h j x (V*v)) s := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have a : ContDiffAt ℝ ∞ (fun v => V*v) s := contDiffAt_const.mul contDiffAt_id
  have b := a.sub (contDiffAt_const (c := h))
  have h0 : 0 < V*s := by linarith [(hy 0 h₀).1]
  have h1 : 0 < V*s-h := by linarith [(hy 1 h₁).1]
  exact contDiffAt_const.mul
    ((((hg (x+h+j) _ (by linarith [(hx 1 h₁ 1 h₁).1]) h1).comp s b).sub
      ((hg (x+h) _ (by linarith [(hx 1 h₁ 0 h₀).1]) h1).comp s b)).sub
     (((hg (x+j) _ (by linarith [(hx 0 h₀ 1 h₁).1]) h0).comp s a).sub
      ((hg x _ (by linarith [(hx 0 h₀ 0 h₀).1]) h0).comp s a)))

theorem smooth_phase (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ContDiffAt ℝ ∞ (phase a) b :=
  (((contDiffAt_const (c := a)).div contDiffAt_id hb.ne').sqrt
    (div_pos ha hb).ne').arctan

theorem smooth_dy (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ContDiffAt ℝ ∞ (dy a) b :=
  contDiffAt_const.div ((contDiffAt_const.mul (contDiffAt_id.sqrt hb.ne')).mul
    (contDiffAt_const.add contDiffAt_id)) (by dsimp; positivity)

theorem box_parts {x h j U V k : ℝ} {f : ℝ → ℂ}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ 1 f)
    (hu : 0 < U) (hv : 0 < V)
    (hx : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, x+t*h+u*j ∈ Icc (U/4) (4*U))
    (hy : ∀ s ∈ tsupport f, ∀ t ∈ Icc (0:ℝ) 1, V*s-t*h ∈ Icc (V/4) (4*V))
    (hl : 0 < scale k h j U V) :
    ‖osc (fun v => k * diff phase h j x (V*v)) f‖ ≤
    ((∫ s, ‖deriv f s‖) + ∫ s, ‖f s‖) * (12582912/scale k h j U V) := by
  apply local_parts (d := fun v => k*V * diff dy h j x (V*v)) hc hf (by positivity)
  intro s hs
  obtain ⟨a,_,b⟩ := local_denominator hu hv hx (hy s hs) hl
  exact ⟨a,(smooth_shift k smooth_phase hu hv hx (hy s hs)).of_le (by exact_mod_cast (show (1 : ℕ∞) ≤ ⊤ from le_top)),
    (smooth_shift (k*V) smooth_dy hu hv hx (hy s hs)).of_le (by exact_mod_cast (show (1 : ℕ∞) ≤ ⊤ from le_top)),b⟩

end QuadraticTwists.Hilbert.Phase
