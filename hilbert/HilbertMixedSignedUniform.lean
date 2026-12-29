import HilbertMixedGammaUniform

/-! §25. Uniform real regular estimate relative to the first special cell. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Real MeasureTheory

theorem mixed_signed_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n → Even (n+1) → MixedFourierLaw n →
      ∀ t : ℝ, t ≠ 0 →
      mixedArch n none ≠ 0 ∧
      ‖mixedArch n (some t) / mixedArch n none‖ ≤
        C * Real.sqrt ((n:ℝ)+1) / (1+((n:ℝ)+1)*|t|)^2 := by
  obtain ⟨C,hC,h⟩ := mixed_gamma_uniform
  refine ⟨C,hC,?_⟩
  intro n hn he hf t ht
  let l := (n+1)/2
  have hl : 2 ≤ l := by unfold l; omega
  have hl' : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hk : 2*(l:ℝ) = (n:ℝ)+1 := by
    exact_mod_cast Nat.mul_div_cancel' he.two_dvd
  have hG := Real.Gamma_pos_of_pos hl'
  have hm : 0 < projMass n := by
    have : 0 < n := by omega
    unfold projMass
    positivity
  let B := projMass n * (Real.Gamma l / (2*π)^l) * Real.exp (-2*π)
  have hB : 0 < B := by unfold B; positivity
  have hb : mixedArch n none = (B:ℂ) := mixed_arch_identity n hn hf he
  refine ⟨by rw [hb]; exact Complex.ofReal_ne_zero.mpr hB.ne',?_⟩
  rw [norm_div,hb,Complex.norm_real,Real.norm_of_nonneg hB.le,div_le_iff₀ hB]
  have h1 := (mixed_signed_mass n hn hf he t).trans
    (mul_le_mul_of_nonneg_left (h l hl t ht) (by positivity))
  rw [hk] at h1
  refine h1.trans_eq ?_
  unfold B
  ring

theorem mixed_signed_fourier (hf : FourierOne) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n → Even (n+1) → ∀ t : ℝ, t ≠ 0 →
      mixedArch n none ≠ 0 ∧
      ‖mixedArch n (some t) / mixedArch n none‖ ≤
        C * Real.sqrt ((n:ℝ)+1) / (1+((n:ℝ)+1)*|t|)^2 := by
  obtain ⟨C,hC,h⟩ := mixed_signed_uniform
  exact ⟨C,hC,fun n hn he => h n hn he (mixed_fourier_law hf n (by omega))⟩

end QuadraticTwists.Hilbert.Hecke
