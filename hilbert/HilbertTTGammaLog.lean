import Mathlib
import HilbertSpectralDivision

/-!
# §26, TeX 5970–5972. Logarithmic derivative of the real TT Mellin product

Use the Gamma derivative at integral arguments in Mathlib's
NumberTheory.Harmonic.GammaDeriv. Each half-weight contributes a bounded
error independently, including at half-weight two. The factor independent
of the Mellin variable can contain the Weyl sign.
-/

noncomputable section
namespace QuadraticTwists.Hilbert.Hecke

open Finset

def ttGammaRatio (l : ℕ) (s : ℂ) : ℂ :=
  (Complex.Gamma (l + s) / Complex.Gamma l) / ((↑(2 * Real.pi : ℝ) : ℂ) ^ s)

def ttGammaSlope (l : ℕ) : ℝ :=
  -Real.eulerMascheroniConstant + harmonic (l - 1) - Real.log (2 * Real.pi)

def ttGammaCost : ℝ :=
  1 + |Real.eulerMascheroniConstant + Real.log (2 * Real.pi) + Real.log 2|

theorem tt_gamma_zero {l : ℕ} (hl : 0 < l) : ttGammaRatio l 0 = 1 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  simp only [ttGammaRatio, add_zero, Complex.cpow_zero, div_one, Nat.cast_succ,
    Complex.Gamma_nat_eq_factorial]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

theorem tt_gamma_deriv {l : ℕ} (hl : 0 < l) :
    HasDerivAt (ttGammaRatio l) (ttGammaSlope l : ℂ) 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  have hg := (Complex.hasDerivAt_Gamma_nat n)
  have hg' : HasDerivAt (fun s : ℂ => Complex.Gamma ((n : ℂ) + 1 + s))
      ((n.factorial : ℂ) * (-(Real.eulerMascheroniConstant : ℂ) + harmonic n)) 0 := by
    simpa only [Function.comp_def, mul_one] using
      (show HasDerivAt Complex.Gamma
        ((n.factorial : ℂ) * (-(Real.eulerMascheroniConstant : ℂ) + harmonic n))
        ((fun s : ℂ => (n : ℂ) + 1 + s) 0) from by simpa using hg).comp 0
          ((hasDerivAt_id' (0 : ℂ)).const_add ((n : ℂ) + 1))
  have hp := (hasDerivAt_id' (0 : ℂ)).const_cpow
    (Or.inl (Complex.ofReal_ne_zero.mpr (by positivity : (2 * Real.pi : ℝ) ≠ 0)))
  unfold ttGammaRatio
  simp only [Nat.cast_succ]
  refine ((hg'.div_const _).div hp (by simp)).congr_deriv ?_
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp only [ttGammaSlope, Nat.succ_sub_one, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_neg, Complex.ofReal_ratCast, Complex.ofReal_log (by positivity :
    0 ≤ 2 * Real.pi), add_zero, Complex.Gamma_nat_eq_factorial, Complex.cpow_zero,
    mul_one, one_mul, div_self hn, mul_div_cancel_left₀ _ hn, one_pow, div_one]

theorem tt_gamma_comparison {l : ℕ} (hl : 0 < l) :
    |ttGammaSlope l - Real.log (2 * (l : ℝ))| ≤ ttGammaCost := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  have ha : |(harmonic n : ℝ) - Real.log (n.succ : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (log_add_one_le_harmonic n))]
    have hlog : Real.log n ≤ Real.log (n.succ : ℝ) := by
      by_cases hn : n = 0
      · simp [hn]
      exact Real.log_le_log (by positivity) (by exact_mod_cast n.le_succ)
    linarith [harmonic_le_one_add_log n]
  rw [Real.log_mul (by norm_num) (by positivity), ttGammaSlope, Nat.succ_sub_one,
    show -Real.eulerMascheroniConstant + (harmonic n : ℝ) - Real.log (2 * Real.pi) -
      (Real.log 2 + Real.log (n.succ : ℝ)) =
      ((harmonic n : ℝ) - Real.log (n.succ : ℝ)) -
      (Real.eulerMascheroniConstant + Real.log (2 * Real.pi) + Real.log 2) by ring]
  exact (abs_sub _ _).trans (add_le_add_right ha _)

/-- The beta integral I_v in the transformed formula at 5887. -/
def ttGammaMass (n l : ℕ) : ℂ :=
  (↑((n : ℝ) / (4 * Real.pi) * 2 ^ (n + 1)) : ℂ) * Complex.betaIntegral l l

theorem tt_gamma_mass {n l : ℕ} (hl : 0 < l) (hn : n + 1 = l + l) :
    ttGammaMass n l = ((projMass n * (Real.Gamma l / (2 * Real.pi) ^ l) ^ 2 : ℝ) : ℂ) := by
  have hp : 0 < (l : ℂ).re := by simpa using hl
  have hb := Complex.Gamma_mul_Gamma_eq_betaIntegral hp hp
  rw [← Nat.cast_add, ← hn, Nat.cast_succ, Complex.Gamma_nat_eq_factorial] at hb
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hb' := (eq_div_iff hf).mpr (by rw [hb, mul_comm (Complex.betaIntegral _ _)] :
    Complex.betaIntegral l l * (n.factorial : ℂ) = Complex.Gamma l * Complex.Gamma l)
  rw [ttGammaMass, hb', ← Complex.ofReal_natCast l, Complex.Gamma_ofReal,
    ← Complex.ofReal_natCast n.factorial, ← Complex.ofReal_mul, ← Complex.ofReal_div,
    ← Complex.ofReal_mul, Complex.ofReal_inj, projMass]
  have hp' : (4 * Real.pi) ^ (n + 1) = 2 ^ (n + 1) * ((2 * Real.pi) ^ l) ^ 2 := by
    rw [show 4 * Real.pi = 2 * (2 * Real.pi) by ring, mul_pow, hn, pow_add (2 * Real.pi), sq]
  rw [hp', div_pow]
  have hx : ((2 * Real.pi) ^ l) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

variable {V : Type*} [Fintype V]

def ttGammaError (l : V → ℕ) : ℝ :=
  ∑ v, (ttGammaSlope (l v) - Real.log (2 * (l v : ℝ)))

theorem tt_gamma_error_bound (l : V → ℕ) (hl : ∀ v, 0 < l v) :
    ‖(ttGammaError l : ℂ)‖ ≤ Fintype.card V * ttGammaCost := by
  rw [Complex.norm_real, Real.norm_eq_abs, ttGammaError]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum (s := (univ : Finset V)) fun v _ => tt_gamma_comparison (hl v)

theorem tt_gamma_product (l : V → ℕ) (hl : ∀ v, 0 < l v) :
    HasDerivAt (fun s => ∏ v, ttGammaRatio (l v) s)
      ((Real.log (∏ v, 2 * (l v : ℝ)) : ℂ) + ttGammaError l) 0 := by
  classical
  have hp : ∀ v ∈ (univ : Finset V), 2 * (l v : ℝ) ≠ 0 := by
    intro v _
    have := hl v
    positivity
  refine (HasDerivAt.finset_prod (u := univ) (f := fun v => ttGammaRatio (l v))
    (f' := fun v => (ttGammaSlope (l v) : ℂ)) (fun v _ => tt_gamma_deriv (hl v))).congr_deriv ?_
  simp only [tt_gamma_zero (hl _), prod_const_one, one_smul, ttGammaError,
    Real.log_prod _ _ hp, sum_sub_distrib, Complex.ofReal_sub, Complex.ofReal_sum]
  ring

/-- Transformed real product at 5887, with the total cell multiplier σ. -/
def ttGammaMellin (n l : V → ℕ) (σ s : ℂ) : ℂ :=
  σ * ∏ v, ttGammaMass (n v) (l v) * ttGammaRatio (l v) s

open NumberField

theorem tt_gamma_mellin_zero {F : Type} [Field F] [NumberField F]
    (n l : InfinitePlace F → ℕ) (hl : ∀ v, 0 < l v)
    (hn : ∀ v, n v + 1 = l v + l v) (σ : ℂ) :
    ttGammaMellin n l σ 0 = (((∏ v, projMass (n v)) * spectralGamma l ^ 2 : ℝ) : ℂ) * σ := by
  unfold ttGammaMellin spectralGamma
  rw [mul_comm σ, ← prod_pow, ← prod_mul_distrib, Complex.ofReal_prod]
  apply congrArg (· * σ)
  refine prod_congr rfl fun v _ => ?_
  rw [tt_gamma_zero (hl v), mul_one, tt_gamma_mass (hl v) (hn v)]

/-- The logarithmic scale is the product of full weights k_v = 2 l_v.
The error does not depend on the cell or the ideal. -/
theorem tt_gamma_mellin_deriv (n l : V → ℕ) (hl : ∀ v, 0 < l v) (σ : ℂ) :
    HasDerivAt (ttGammaMellin n l σ) (ttGammaMellin n l σ 0 *
      ((Real.log (∏ v, 2 * (l v : ℝ)) : ℂ) + ttGammaError l)) 0 := by
  unfold ttGammaMellin
  simp only [prod_mul_distrib, tt_gamma_zero (hl _), prod_const_one, mul_one, ← mul_assoc]
  simpa only [prod_mul_distrib] using (tt_gamma_product l hl).const_mul
    (σ * ∏ v, ttGammaMass (n v) (l v))

end QuadraticTwists.Hilbert.Hecke
