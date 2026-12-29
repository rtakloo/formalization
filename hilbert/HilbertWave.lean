import HilbertLocalPoisson
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! §27. Local composition estimates for exp(i p). Only positive
derivatives of p enter. Its value need not be uniformly bounded. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Oscillation
open Real Set
open scoped ContDiff

theorem pure_wave (n : ℕ) :
    iteratedDeriv n (wave id) = fun x => wave id x * Complex.I^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext x
    have h := (((hasDerivAt_id' x).ofReal_comp.mul_const Complex.I).cexp).mul_const
      (Complex.I^n)
    apply h.deriv.trans
    simp [wave,pow_succ]
    ring

theorem wave_bound {p : ℝ → ℝ} {s D : ℝ} (n : ℕ) (hp : ContDiffAt ℝ ∞ p s)
    (hb : ∀ i : ℕ, 1 ≤ i → i ≤ n → ‖iteratedDeriv i p s‖ ≤ D^i) :
    ‖iteratedDeriv n (wave p) s‖ ≤ (n.factorial:ℝ)*D^n := by
  have h : ContDiffAt ℝ (n:WithTop ℕ∞) p s := contDiffAt_infty.mp hp n
  obtain ⟨u,hu,hd⟩ := h.contDiffOn le_rfl (by simp)
  have hs := mem_interior_iff_mem_nhds.mpr hu
  have hw : ContDiff ℝ (n:WithTop ℕ∞) (wave id) :=
    (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  have h1 (i : ℕ) (_ : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i (wave id) univ (p s)‖ ≤ (1:ℝ) := by
    rw [iteratedFDerivWithin_univ,norm_iteratedFDeriv_eq_norm_iteratedDeriv,pure_wave]
    simp [norm_mul,wave_norm]
  have h2 (i : ℕ) (hi : 1 ≤ i) (hn : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i p (interior u) s‖ ≤ D^i := by
    rw [iteratedFDerivWithin_of_isOpen i isOpen_interior hs,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hb i hi hn
  have H := norm_iteratedFDerivWithin_comp_le hw.contDiffOn (hd.mono interior_subset)
    le_rfl uniqueDiffOn_univ isOpen_interior.uniqueDiffOn (mapsTo_univ p _) hs h1 h2
  rw [iteratedFDerivWithin_of_isOpen n isOpen_interior hs,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv,mul_one] at H
  exact H

end QuadraticTwists.Hilbert.Oscillation
