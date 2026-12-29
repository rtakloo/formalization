import HilbertWWOrbitals

/-! §25. Archimedean diagonal of the WW trace. Write k=n+1.
The numerator 2^k clears the denominator in 1+ix/2. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Complex Finset MeasureTheory

def projMass (n : ℕ) : ℝ :=
  n/(4*Real.pi) * ((4*Real.pi)^(n+1)/n.factorial)

def realUpper (n : ℕ) :=
  (n:ℂ)/(4*Real.pi) * (2:ℂ)^(n+1) *
    ∫ x : ℝ, charOne x / (2+x*I)^(n+1)

theorem real_upper (hf : FourierOne) (n : ℕ) (hn : 1 ≤ n) :
    realUpper n = (projMass n:ℂ) * (↑(Real.exp (-2*Real.pi)):ℂ)^2 := by
  rw [realUpper,hf n hn 2 (by norm_num),gammaOne,projMass,ofReal_exp,
    ← exp_nat_mul]
  unfold freq
  push_cast
  rw [show -(2*(Real.pi:ℂ))*2 = 2*(-2*Real.pi) by ring,
    show 4*(Real.pi:ℂ) = 2*(2*Real.pi) by ring,mul_pow (2:ℂ) (2*Real.pi:ℂ) (n+1)]
  ring

theorem arch_upper (hf : FourierOne) {V : Type} [Fintype V]
    (n : V → ℕ) (hn : ∀ j, 3 ≤ n j) :
    (∏ j, realUpper (n j)) = ↑((∏ j, projMass (n j)) *
      Real.exp (-2*Real.pi*Fintype.card V)^2) := by
  simp_rw [fun j => real_upper hf (n j) (by have := hn j; omega)]
  rw [prod_mul_distrib,prod_const,card_univ,ofReal_mul,ofReal_prod,
    mul_comm (-2*Real.pi),Real.exp_nat_mul,ofReal_pow,ofReal_pow,pow_right_comm]

end QuadraticTwists.Hilbert.Hecke
