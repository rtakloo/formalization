import HilbertQuotient
import HilbertReciprocal

/-! §27. Construct the whole derivative tower for a smooth compactly
supported amplitude and apply Fourier integration by parts at every order. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Oscillation
open MeasureTheory
open scoped ContDiff

theorem compact_tower {f : ℝ → ℂ} (hc : HasCompactSupport f) (n : ℕ) :
    HasCompactSupport (iteratedDeriv n f) := by
  induction n with
  | zero => simpa using hc
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem tower {f : ℝ → ℂ} (hc : HasCompactSupport f) (hd : ContDiff ℝ ∞ f) (n : ℕ) :
    Integrable (iteratedDeriv n f) ∧
    ∀ x, HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n+1) f x) x := by
  refine ⟨((contDiff_infty.mp hd n).continuous_iteratedDeriv n le_rfl).integrable_of_hasCompactSupport
    (compact_tower hc n),fun x => ?_⟩
  rw [iteratedDeriv_succ]
  exact ((contDiff_infty.mp hd (n+1)).differentiable_iteratedDeriv n (by exact_mod_cast Nat.lt_succ_self n) x).hasDerivAt

theorem fourier_tower {f : ℝ → ℂ} (hc : HasCompactSupport f) (hd : ContDiff ℝ ∞ f)
    (q : ℝ) (b : ℕ) :
    ‖osc (fun x => q*x) f‖ * |q|^b ≤ ∫ x, ‖iteratedDeriv b f x‖ := by
  simpa using repeat_parts q (fun n => iteratedDeriv n f) b
    (fun j _ => (tower hc hd j).1) (fun j _ => (tower hc hd j).2)

theorem localized_tower {p : ℝ → ℝ} {f : ℝ → ℂ}
    (hc : HasCompactSupport f) (hd : ContDiff ℝ ∞ f)
    (hp : ∀ x ∈ tsupport f, ContDiffAt ℝ ∞ p x) (q : ℝ) (b : ℕ) :
    ‖osc (fun x => q*x) (wave p * f)‖ * |q|^b ≤
      ∫ x, ‖iteratedDeriv b (wave p * f) x‖ := by
  apply fourier_tower hc.mul_left
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport f
  · have h := hp x hx
    change ContDiffAt ℝ ∞ (fun y => Complex.exp ((p y : ℂ) * Complex.I) * f y) x
    exact (((Complex.ofRealCLM.contDiff.contDiffAt.comp x h).mul contDiffAt_const).cexp).mul hd.contDiffAt
  have hz := not_mem_tsupport_iff_eventuallyEq.mp hx
  apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
  filter_upwards [hz] with y hy
  simp [Pi.mul_apply,hy]

end QuadraticTwists.Hilbert.Oscillation
