import HilbertIndexRange
import HilbertSphericalScalar
import Mathlib.RingTheory.Coprime.Lemmas

/-! §24. Recover the ideal coefficient from normalized local Satake factors. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))} {K : ℝ}
    (a : Ideal (𝓞 F) → ℂ) (one : a 1 = 1)
    (mult : ∀ I J, IsCoprime I J → a (I*J) = a I * a J)
include one mult

theorem hecke_index_product (r : Places S K → ℕ) :
    a (idealIndex r) = ∏ q, a (q.val ^ r q) := by
  suffices ∀ T : Finset (Places S K), a (∏ q ∈ T, q.val ^ r q) =
      ∏ q ∈ T, a (q.val ^ r q) from this univ
  intro T
  induction T using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty,one]
  | @insert q T hq ih =>
    rw [prod_insert hq,prod_insert hq,mult,ih]
    apply IsCoprime.prod_right
    intro p hp
    haveI := q.property.2.1.isMaximal q.property.1
    haveI := p.property.2.1.isMaximal p.property.1
    have hne : q.val ≠ p.val := fun h => hq ((show q = p from Subtype.ext h).symm ▸ hp)
    exact (Ideal.isCoprime_of_isMaximal hne).pow

theorem hecke_basis_ideal (x : Places S K → ℝ) (α : Places S K → ℂ)
    (hn : ∀ q, α q ≠ 0) (ht : ∀ q, α q + (α q)⁻¹ = (x q : ℂ))
    (localFactor : ∀ q : Places S K, ∀ r : ℕ,
      a (q.val ^ r) = ∑ j ∈ range (r+1), α q ^ (2*(j:ℤ)-(r:ℤ)))
    (I : Ideal (𝓞 F)) (hl : 1 ≤ (Ideal.absNorm I : ℝ)) (hu : (Ideal.absNorm I : ℝ) ≤ K)
    (hc : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∈ S → ¬ w.maximalIdeal.asIdeal ∣ I) :
    (Primes.basis (heckeExponents I) x : ℂ) = a I := by
  refine Eq.trans ?_ (congrArg a (full_index hl hu hc))
  rw [hecke_index_product a one mult,Primes.basis,Complex.ofReal_prod]
  refine prod_congr rfl fun q _ => ?_
  rw [localFactor,← satake_laurent _ (hn q),satake_polynomial _ _ (mul_inv_cancel₀ (hn q)) _ (ht q)]

end QuadraticTwists.Hilbert.Hecke
