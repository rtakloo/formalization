import Manin.IdealFactors
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic

/-! §3. The logarithmic shift and the normalized ideal weights factor through
the prime exponents of integral ideals coprime to the given modulus. -/

namespace Manin

open scoped NumberField nonZeroDivisors

variable {K H J : Type*} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}

/-- Regard an allowed prime as an ideal coprime to the modulus. -/
noncomputable def primeToIdealOfPrime (P : PrimeAway q) : PrimeToIdeal q :=
  ⟨P.val, P.property.1.ne_zero, primeAway_coprime P⟩

/-- Only require the unit and product laws on ideals coprime to the modulus. -/
def IdealMultiplicative [CommMonoid H] (c : PrimeToIdeal q → H) : Prop :=
  (∀ I, I.val = 1 → c I = 1) ∧
    ∀ I J L, L.val = I.val * J.val → c L = c I * c J

omit [NumberField K] in
theorem idealMultiplicative_comp [CommMonoid H] [CommMonoid J] {c : PrimeToIdeal q → H}
    (hc : IdealMultiplicative c) (χ : H →* J) : IdealMultiplicative (fun I => χ (c I)) := by
  constructor
  · intro I hI
    dsimp only
    rw [hc.1 I hI, map_one]
  · intro I J L hL
    dsimp only
    rw [hc.2 I J L hL, map_mul]

theorem idealMultiplicative_eq_prod [CommMonoid H] {c : PrimeToIdeal q → H}
    (hc : IdealMultiplicative c) (I : PrimeToIdeal q) :
    c I = (idealExponentEquiv q I).prod (fun P n => c (primeToIdealOfPrime P) ^ n) := by
  have aux (f : PrimeAway q →₀ ℕ) :
      c (idealOfExponents f) = f.prod (fun P n => c (primeToIdealOfPrime P) ^ n) := by
    induction f using Finsupp.induction_linear with
    | zero =>
      rw [Finsupp.prod_zero_index]
      apply hc.1
      unfold idealOfExponents
      simp
    | add f g hf hg =>
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _), ← hf, ← hg]
      exact hc.2 _ _ _ (Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _))
    | single P n =>
      rw [Finsupp.prod_single_index (h := fun P n => c (primeToIdealOfPrime P) ^ n) (pow_zero _)]
      have hv (m : ℕ) : (idealOfExponents (Finsupp.single P m)).val = P.val ^ m :=
        Finsupp.prod_single_index (h := fun (P : PrimeAway q) (n : ℕ) => P.val ^ n) (pow_zero _)
      induction n with
      | zero =>
        rw [pow_zero]
        exact hc.1 _ ((hv 0).trans (pow_zero _))
      | succ n ih =>
        rw [pow_succ, ← ih]
        apply hc.2
        rw [hv, hv, pow_succ]
        rfl
  have he : idealOfExponents (idealExponentEquiv q I) = I :=
    (idealExponentEquiv q).symm_apply_apply I
  exact (congrArg c he).symm.trans (aux (idealExponentEquiv q I))

theorem idealNorm_multiplicative : IdealMultiplicative (idealNorm (q := q)) := by
  constructor
  · intro I hI
    simp only [idealNorm, hI, map_one, Nat.cast_one]
  · intro I J L hL
    simp only [idealNorm, hL, map_mul, Nat.cast_mul]

theorem log_idealNorm_eq_sum (I : PrimeToIdeal q) :
    Real.log (idealNorm I) =
      (idealExponentEquiv q I).sum (fun P n => n • Real.log (idealNorm (primeToIdealOfPrime P))) := by
  rw [idealMultiplicative_eq_prod idealNorm_multiplicative I, Finsupp.log_prod]
  · simp only [Real.log_pow, nsmul_eq_mul]
  · intro P h
    exact (pow_ne_zero _ (zero_lt_one.trans_le (one_le_idealNorm _)).ne' h).elim

theorem idealWeight_eq_prod {χ : PrimeToIdeal q → ℂ} (hχ : IdealMultiplicative χ)
    (I : PrimeToIdeal q) :
    χ I / (idealNorm I : ℂ) = (idealExponentEquiv q I).prod
      (fun P n => (χ (primeToIdealOfPrime P) / (idealNorm (primeToIdealOfPrime P) : ℂ)) ^ n) := by
  have hm : IdealMultiplicative (fun I => χ I / (idealNorm I : ℂ)) := by
    constructor
    · intro I hI
      dsimp only
      rw [hχ.1 I hI, idealNorm_multiplicative.1 I hI, Complex.ofReal_one, div_one]
    · intro I J L hL
      dsimp only
      rw [hχ.2 I J L hL, idealNorm_multiplicative.2 I J L hL, Complex.ofReal_mul,
        div_mul_div_comm]
  exact idealMultiplicative_eq_prod hm I

end Manin
