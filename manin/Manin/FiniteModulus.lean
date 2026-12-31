import Manin.FiniteIdeleRow

/-! Lemma 3.3. A higher conductor with the same excluded places
gives the same row. Only the value at a single prime is needed.
The choice of uniformizer is made from the same predicate on idèles. -/
namespace Manin
open IsDedekindDomain
open scoped NumberField nonZeroDivisors

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra K E]
    {q Q : (Ideal (𝓞 E))⁰}

theorem finite_weight_same_prime (χ : NarrowIdele E →* ℂ) (P : PrimeAway q)
    (R : PrimeAway Q) (he : P.val = R.val) :
    narrowIdealWeight χ (primeToIdealOfPrime P) = narrowIdealWeight χ (primeToIdealOfPrime R) := by
  rw [narrowIdealWeight_prime,narrowIdealWeight_prime]
  rcases P with ⟨P,hP⟩
  rcases R with ⟨R,hR⟩
  change P = R at he
  subst R
  rfl

variable {V : ℕ → HeightOneSpectrum (𝓞 K)}
    (hq : ∀ P : Ideal (𝓞 E), Prime P → (¬ P ∣ q.val ↔ ∃ i, P.under (𝓞 K) = (V i).asIdeal))
    (hQ : ∀ P : Ideal (𝓞 E), Prime P → (¬ P ∣ Q.val ↔ ∃ i, P.under (𝓞 K) = (V i).asIdeal))

theorem finite_row_modulus (χ : NarrowIdele E →* ℂ) :
    arithmeticRow hq (narrowIdealWeight χ) = arithmeticRow hQ (narrowIdealWeight χ) := by
  have he : (fun n (P : ↥((V n).asIdeal.primesOver (𝓞 E))) =>
      narrowIdealWeight χ (primeToIdealOfPrime (primeAwayOfOver hq ⟨n,P⟩))) =
      (fun n P => narrowIdealWeight χ (primeToIdealOfPrime (primeAwayOfOver hQ ⟨n,P⟩))) :=
    funext fun _ => funext fun _ => finite_weight_same_prime χ _ _ rfl
  unfold arithmeticRow
  rw [he]

end Manin
