import QuadraticTwists.CrossMass
import QuadraticTwists.MixedIdentity

/-! The product modulus and ordered L-value in the spectral and analytic expressions. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open Filter Topology DirichletCharacter TraceError QuadraticTwists.Exceptions
open QuadraticTwists.Exceptions.PairEuler

def analyticPair (R : Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :=
  twistPair (Joint.first R) (Joint.second R) P hp

theorem analytic_value (R : Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (n : ℕ) :
    (analyticPair R P hp).ψ n = ((MixedDiagonal.ψ R n : ℝ) : ℂ) := by
  rw [← MixedCharacter.real_cast, MixedCharacter.value]
  change pairChar R.D₁.χ R.D₂.χ n = _
  by_cases h : n.Coprime (R.D₁.q * R.D₂.q)
  · exact pairChar_apply _ _ h
  rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp h)]
  by_cases hi : n.Coprime R.D₁.q
  · have hj : ¬ n.Coprime R.D₂.q := fun hj => h (hi.mul_right hj)
    rw [Twist.value,Twist.value,R.D₂.χ.map_nonunit (mt (ZMod.isUnit_iff_coprime _ _).mp hj),mul_zero]
  rw [Twist.value,R.D₁.χ.map_nonunit (mt (ZMod.isUnit_iff_coprime _ _).mp hi),zero_mul]

theorem removed_eq (R : Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    (analyticPair R P hp).removed =
      ((∏ p ∈ P, (1-alpha R.D₁ p * alpha R.D₂ p) : ℝ) : ℂ) := by
  change (∏ p ∈ P, (1 - (analyticPair R P hp).ψ p / p)) = _
  simp only [Complex.ofReal_prod,mixed_alpha_psi,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_div,Complex.ofReal_natCast,analytic_value]

/-- Standard Dirichlet series boundary theorem for nonprincipal characters.
Only ordinary partial sums are used, with no claim of absolute convergence. -/
def OrderedAtOne : Prop :=
  ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
    Tendsto (fun n : ℕ => ∑ m ∈ Finset.Icc 1 n, χ m / (m:ℂ)) atTop (𝓝 (LFunction χ 1))

theorem ordered_eq (ho : OrderedAtOne) (R : Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    LFunction (analyticPair R P hp).ψ 1 = (Lproduct R : ℂ) := by
  have hn : (analyticPair R P hp).ψ ≠ 1 :=
    twist_nonprincipal (Joint.first R) (Joint.second R) P hp R.distinct
  refine tendsto_nhds_unique (ho _ hn) ?_
  have ht := (Complex.continuous_ofReal.tendsto _).comp (MixedCharacter.converges R)
  apply ht.congr
  intro n
  simp only [Function.comp_apply,partialL,Complex.ofReal_sum,Complex.ofReal_div,
    Complex.ofReal_natCast,analytic_value,MixedDiagonal.ψ]

end QuadraticTwists.Arithmetic.Sieve
