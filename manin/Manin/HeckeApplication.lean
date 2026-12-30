import Manin.TateComparison
import Manin.IdealTwist

/-! §8, Lemma 8.1. Conditional application to the weighted ideal
sum, including the passage from the idèle character to the two lines.
The global-to-local comparisons are hypotheses. -/

namespace Manin
open Filter Topology Set
open scoped NumberField nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}
    {G : Type*} {N : G → ℝ} {η : G → ℂ} {χ : PrimeToIdeal q → ℂ}
    {d : ℕ} {arch : ℝ → G} {Z : ℂ → ℂ} {A : ℝ} {U : Set ℂ}
    (hd : 0 < d) (harch : ∀ t, η (arch t) = 1)
    (hdiag : ∀ t, N (arch t) = Real.exp (d * t)) (hη : ∃ x, η x ≠ 1)
    (hN : ∀ x, N x ≠ 0) (ho : IsOpen U) (hu : {s : ℂ | 1 ≤ s.re} ⊆ U)
    (ha : 0 < A) (hZ : DifferentiableOn ℂ Z U)
    (hZsum : ∀ s : ℂ, 1 < s.re →
      HasSum (fun i : PrimeToIdeal q => (idealNorm i : ℂ) ^ (-s)) (Z s + (A : ℂ) / (s - 1)))
    (hn : ∀ i, ‖χ i‖ = 1)
    (hχ : TateComparison N η χ) (hχ' : TateComparison N (fun x => star (η x)) (fun i => star (χ i)))

include hd harch hdiag hη hN ho hu ha hZ hZsum hn hχ hχ'

theorem hecke_cancellation_of_tate (ht : SimplePoleTauberian) :
    Tendsto (fun X : ℝ => (∑ i ∈ normWindow q X, χ i) / (X : ℂ)) atTop (𝓝 0) :=
  hecke_cancellation_of_continuations ht hn ha
    (idealContinuations_of_tate_on hd harch hdiag hη hN ho hu hZ hZsum hχ hχ')

theorem twistInput_of_tate (hm : IdealMultiplicative χ) :
    TwistInput (.twisted χ) :=
  ⟨hm,hn,A,ha,idealContinuations_of_tate_on hd harch hdiag hη hN ho hu hZ hZsum hχ hχ'⟩

end Manin
