import Manin.IdealEuler
import Manin.TensorBoxes
import Manin.IdealCharacters

/-! §3. The coordinate data cover both the norm series in an active
coordinate and the point mass at zero in an omitted coordinate. -/

namespace Manin
open Filter Topology MeasureTheory
open scoped NumberField nonZeroDivisors

def EulerCoordinate {P : Type} (u : P → ℝ) (z : P → ℂ) (ρ : ℂ) : Prop :=
  ∃ (α : Type) (L : α → ℝ) (weight : α → ℂ) (f : α ≃ (P →₀ ℕ)),
    (∀ i, L i = (f i).sum (fun p k => k • u p)) ∧
    (∀ i, weight i = (f i).prod (fun p k => z p ^ k)) ∧
    (∀ b, {i | L i ≤ b}.Finite) ∧ IntervalBound L weight ∧
    ∀ ψ : ℝ → ℂ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun t : ℝ => ∑' i, weight i * ψ (L i - t)) atTop (𝓝 (ρ * ∫ s, ψ s))

theorem eulerCoordinate_missing {P : Type} [IsEmpty P] (u : P → ℝ) (z : P → ℂ) :
    EulerCoordinate u z 0 := by
  refine ⟨Unit,fun _ => 0,fun _ => 1,Equiv.ofUnique _ _,?_,?_,
    fun _ => Set.toFinite _,intervalBound_missing,?_⟩
  · intro i
    exact (Finset.sum_eq_zero fun p _ => isEmptyElim p).symm
  · intro i
    exact (Finset.prod_eq_one fun p _ => isEmptyElim p).symm
  · intro ψ _ hk
    simpa only [tsum_fintype,Fintype.sum_unique,one_mul,zero_mul,integral_dirac] using
      tendsto_missing_coordinate hk

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}

theorem eulerCoordinate_ideal {χ : PrimeToIdeal q → ℂ} {c : ℝ} {ρ : ℂ}
    (hm : IdealMultiplicative χ) (hn : ∀ I, ‖χ I‖ ≤ 1)
    (hcnt : Tendsto (fun X : ℝ => ((normWindow q X).card : ℝ) / X) atTop (𝓝 c))
    (hχ : Tendsto (fun X : ℝ => (∑ i ∈ normWindow q X, χ i) / (X : ℂ)) atTop (𝓝 ρ)) :
    EulerCoordinate (fun P : PrimeAway q => Real.log (idealNorm (primeToIdealOfPrime P)))
      (fun P => χ (primeToIdealOfPrime P) / (idealNorm (primeToIdealOfPrime P) : ℂ)) ρ := by
  classical
  refine ⟨PrimeToIdeal q,fun I => Real.log (idealNorm I),
    fun I => χ I / (idealNorm I : ℂ),idealExponentEquiv q,log_idealNorm_eq_sum,
    idealWeight_eq_prod hm,?_,intervalBound_ideal one_le_idealNorm (mem_normWindow q) hcnt hn,?_⟩
  · intro b
    exact (finite_idealNorm_le q (Real.exp b)).subset fun I hi =>
      (Real.log_le_iff_le_exp (zero_lt_one.trans_le (one_le_idealNorm I))).mp hi
  · intro ψ hc hk
    exact (tendsto_ideal_series one_le_idealNorm (mem_normWindow q) hcnt hn hχ hc hk).2

end Manin
