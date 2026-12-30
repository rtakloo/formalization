import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! §8, Lemma 8.1. Restriction to the positive diagonal distinguishes the
complex exponents. This rules out both exceptional quasi-characters of
Tate's continuation theorem without asserting the continuation itself. -/

namespace Manin

/-- Differentiating at zero avoids any ambiguity from imaginary periods. -/
theorem eq_of_arch_norm_cpow_eq {d : ℕ} (hd : 0 < d) {s r : ℂ}
    (h : ∀ t : ℝ, (Real.exp (d * t) : ℂ) ^ s = (Real.exp (d * t) : ℂ) ^ r) : s = r := by
  have hder (a : ℂ) :
      HasDerivAt (fun t : ℝ => (Real.exp (d * t) : ℂ) ^ a) ((d : ℂ) * a) 0 := by
    have heq : (fun t : ℝ => (Real.exp (d * t) : ℂ) ^ a) =
        fun t : ℝ => Complex.exp (((d * t : ℝ) : ℂ) * a) := by
      funext t
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
        ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
    rw [heq]
    simpa using ((((hasDerivAt_id' (0 : ℝ)).const_mul (d : ℝ)).ofReal_comp).mul_const a).cexp
  have hds := hder s
  rw [funext h] at hds
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd.ne') (hds.unique (hder r))

variable {G : Type*} {N : G → ℝ} {χ : G → ℂ} {d : ℕ} {arch : ℝ → G}
    (hd : 0 < d) (harch : ∀ t, χ (arch t) = 1)
    (hdiag : ∀ t, N (arch t) = Real.exp (d * t))

include hd harch hdiag

theorem tateLine_ne_one (hχ : ∃ x, χ x ≠ 1) (s : ℂ) :
    (fun x => χ x * (N x : ℂ) ^ s) ≠ (fun _ => 1) := by
  intro he
  have hs : s = 0 := by
    refine eq_of_arch_norm_cpow_eq hd fun t => ?_
    simpa only [harch t, hdiag t, one_mul, Complex.cpow_zero] using congrFun he (arch t)
  obtain ⟨x, hx⟩ := hχ
  exact hx (by simpa only [hs, Complex.cpow_zero, mul_one] using congrFun he x)

/-- Nonvanishing is only needed at a witness to nontriviality. -/
theorem tateLine_ne_norm (hχ : ∃ x, χ x ≠ 1 ∧ N x ≠ 0) (s : ℂ) :
    (fun x => χ x * (N x : ℂ) ^ s) ≠ (fun x => (N x : ℂ)) := by
  intro he
  have hs : s = 1 := by
    refine eq_of_arch_norm_cpow_eq hd fun t => ?_
    simpa only [harch t, hdiag t, one_mul, Complex.cpow_one] using congrFun he (arch t)
  obtain ⟨x, hx, hx'⟩ := hχ
  apply hx
  apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hx')
  simpa only [hs, Complex.cpow_one, one_mul] using congrFun he x

theorem tateLine_avoids_poles (hχ : ∃ x, χ x ≠ 1) (hN : ∀ x, N x ≠ 0) (s : ℂ) :
    (fun x => χ x * (N x : ℂ) ^ s) ≠ (fun _ => 1) ∧
    (fun x => χ x * (N x : ℂ) ^ s) ≠ (fun x => (N x : ℂ)) :=
  ⟨tateLine_ne_one hd harch hdiag hχ s,
    tateLine_ne_norm hd harch hdiag (hχ.imp fun x hx => ⟨hx, hN x⟩) s⟩

theorem tateLine_star_avoids_poles (hχ : ∃ x, χ x ≠ 1) (hN : ∀ x, N x ≠ 0) (s : ℂ) :
    (fun x => star (χ x) * (N x : ℂ) ^ s) ≠ (fun _ => 1) ∧
    (fun x => star (χ x) * (N x : ℂ) ^ s) ≠ (fun x => (N x : ℂ)) := by
  refine tateLine_avoids_poles (χ := fun x => star (χ x)) hd
    (fun t => by simp [harch]) hdiag ?_ hN s
  obtain ⟨x, hx⟩ := hχ
  exact ⟨x, fun he => hx (by simpa using congrArg star he)⟩

end Manin
