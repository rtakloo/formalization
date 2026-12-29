import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! §24. The full real-place product is regular on a common half-plane
containing zero for all positive half-weights. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
variable {V : Type} [Fintype V] (l : V → ℕ)

def mellinGamma (s : ℂ) : ℂ :=
  ∏ v, Complex.Gamma ((l v : ℂ) + s) / ((2*Real.pi : ℝ) : ℂ) ^ ((l v : ℂ) + s)

omit [Fintype V] in
theorem mellinGamma_pos (hl : ∀ v, 0 < l v) (s : ℂ) (hs : -1 < s.re) (v : V) :
    0 < ((l v : ℂ) + s).re := by
  have hv : (1 : ℝ) ≤ l v := by exact_mod_cast hl v
  rw [Complex.add_re,Complex.natCast_re]
  linarith

theorem mellinGamma_regular (hl : ∀ v, 0 < l v) (s : ℂ) (hs : -1 < s.re) :
    DifferentiableAt ℂ (mellinGamma l) s := by
  unfold mellinGamma
  apply DifferentiableAt.finset_prod
  intro v _
  have hd : DifferentiableAt ℂ (fun z : ℂ => (l v : ℂ) + z) s := by fun_prop
  have hr : ((2*Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hg : DifferentiableAt ℂ Complex.Gamma ((l v : ℂ) + s) := by
    apply Complex.differentiableAt_Gamma
    intro m hm
    have h := mellinGamma_pos l hl s hs v
    rw [hm,Complex.neg_re,Complex.natCast_re] at h
    exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg m))) h
  exact (hg.comp s hd).div (hd.const_cpow (Or.inl hr))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl hr))

theorem mellinGamma_zero :
    mellinGamma l 0 = ((∏ v, Real.Gamma (l v) / (2 * Real.pi) ^ l v : ℝ) : ℂ) := by
  simp only [mellinGamma,add_zero,Complex.cpow_natCast,Complex.ofReal_prod,
    Complex.ofReal_div,Complex.ofReal_pow,← Complex.Gamma_ofReal,Complex.ofReal_natCast]

end QuadraticTwists.Hilbert.Hecke
