import HilbertMollifierReindex
import Mathlib.Data.Fintype.Units
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.RingTheory.DedekindDomain.Ideal

/-! §28, lines 6466–6475, 6494–6505, 6531–6542. The sharp first sum
uses the cardinality of the unit group of the actual quotient ring. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset QuadraticTwists.Squarefree
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))} {X : ℝ}

theorem sf_totient (d : Divisor (Places S X)) :
    (Nat.card (𝓞 F ⧸ sf d)ˣ : ℝ) = phi normP d := by
  let e := IsDedekindDomain.quotientEquivPiOfProdEq (sf d)
    (fun q : Places S X => q.val) (fun q => if d q then 1 else 0)
    (fun q => Ideal.prime_of_isPrime q.property.1 q.property.2.1)
    (fun _ _ h he => h (Subtype.ext he)) rfl
  rw [Nat.card_congr ((Units.mapEquiv e.toMulEquiv).trans MulEquiv.piUnits).toEquiv,
    Nat.card_pi, Nat.cast_prod]
  unfold phi
  refine prod_congr rfl fun q _ => ?_
  let count := fun I : Ideal (𝓞 F) => (Nat.card (𝓞 F ⧸ I)ˣ : ℝ)
  change count (q.val ^ (if d q then 1 else 0 : ℕ)) = _
  by_cases h : d q = true
  · simp only [h, if_true, pow_one]
    unfold count
    letI : q.val.IsMaximal := q.property.2.1.isMaximal q.property.1
    letI := Ideal.Quotient.field q.val
    have hp : 1 ≤ Nat.card (𝓞 F ⧸ q.val) :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp q.property.1)
    rw [Nat.card_units, Nat.cast_sub hp, Nat.cast_one]
    rfl
  · simp only [if_neg h, pow_zero, Ideal.one_eq_top]
    unfold count
    rw [Nat.card_unique, Nat.cast_one]

theorem ideal_first_sharp (S : Set (Ideal (𝓞 F))) (X : ℝ) :
    (∑ I ∈ eligible S X, xValue normP (cut (normP (S:=S) (X:=X)) X) (bits I) /
      (Ideal.absNorm I : ℝ)) =
    ∑ I ∈ eligible S X, 1 / (Nat.card (𝓞 F ⧸ I)ˣ : ℝ) := by
  rw [ideal_first_sum (cut (normP (S:=S) (X:=X)) X) (fun d h => by simp [cut, not_le.mpr h])]
  unfold eligible Squarefree.H
  rw [sum_image (fun _ _ _ _ h => sf_injective h), sum_filter]
  refine sum_congr rfl fun d _ => ?_
  rw [sf_totient]
  by_cases h : index normP d ≤ X
  · rw [cut, if_pos h, if_pos h, mul_one, one_div]
    unfold weight phi
    rw [← prod_inv_distrib]
    exact prod_congr rfl fun q _ => by cases he : d q <;> simp [mass, he, one_div]
  rw [cut, if_neg h, if_neg h, mul_zero]

end QuadraticTwists.Hilbert.Hecke
