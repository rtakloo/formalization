import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# The product character ψ = χ_iχ_j modulo q_iq_j (§20.2–§20.3)

`pairChar χ₁ χ₂` is the Dirichlet character modulo q₁q₂ obtained by lifting both
characters to level q₁q₂ and multiplying. It is the imprimitive ψ of TeX 3581 and 3678
whose L-function enters (20.2)–(20.4). `pairChar_conductor_prime`: ψ(p) = 0 for every
prime p | q₁q₂, the hypothesis `hb0` of `gzero` and `gratio_bounds`.
`pairChar_apply`: on integers prime to q₁q₂, ψ(n) = χ₁(n)χ₂(n).
-/

noncomputable section
namespace QuadraticTwists.Exceptions
open DirichletCharacter

/-- ψ = χ₁χ₂ at level q₁q₂. -/
def pairChar {q₁ q₂ : ℕ} (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂) :
    DirichletCharacter ℂ (q₁ * q₂) :=
  changeLevel (dvd_mul_right q₁ q₂) χ₁ * changeLevel (dvd_mul_left q₂ q₁) χ₂

theorem pairChar_conductor_prime {q₁ q₂ : ℕ} (χ₁ : DirichletCharacter ℂ q₁)
    (χ₂ : DirichletCharacter ℂ q₂) {p : ℕ} (hp : p.Prime) (hpq : p ∣ q₁ * q₂) :
    pairChar χ₁ χ₂ p = 0 := by
  apply MulChar.map_nonunit
  rw [ZMod.isUnit_iff_coprime]
  intro h
  exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd h hpq)

theorem pairChar_apply {q₁ q₂ : ℕ} (χ₁ : DirichletCharacter ℂ q₁)
    (χ₂ : DirichletCharacter ℂ q₂) {n : ℕ} (hn : n.Coprime (q₁ * q₂)) :
    pairChar χ₁ χ₂ n = χ₁ n * χ₂ n := by
  have hu : IsUnit (n : ZMod (q₁ * q₂)) := (ZMod.isUnit_iff_coprime n _).mpr hn
  obtain ⟨u, hu⟩ := hu
  simp only [pairChar, MulChar.mul_apply]
  rw [← hu, changeLevel_eq_cast_of_dvd, changeLevel_eq_cast_of_dvd, hu]
  rw [ZMod.cast_natCast (dvd_mul_right q₁ q₂), ZMod.cast_natCast (dvd_mul_left q₂ q₁)]

end QuadraticTwists.Exceptions
