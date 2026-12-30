import Manin.HeckeSeries
import Manin.IdealCoordinates
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! §8, Lemma 8.1. Apply the simple-pole case of the Tauberian
result to all three real sequences. The external theorem and analytic
continuation data are ordinary inputs to this deduction. -/

namespace Manin
open Filter Topology Set
open scoped NumberField nonZeroDivisors

/-- Kato (2015), Theorem 3.1, d = m = ℓ = 1. The zero coefficient
is padding. The holomorphic remainder specifies the simple pole. -/
def SimplePoleTauberian : Prop :=
  ∀ (a : ℕ → ℝ) (A : ℝ) (U : Set ℂ) (G : ℂ → ℂ),
    a 0 = 0 → (∀ n, 0 ≤ a n) → 0 < A → IsOpen U → {s : ℂ | 1 ≤ s.re} ⊆ U →
    DifferentiableOn ℂ G U →
    (∀ s : ℂ, 1 < s.re →
      Summable (fun n : ℕ => ‖(a n : ℂ) * (n : ℂ) ^ (-s)‖) ∧
      HasSum (fun n : ℕ => (a n : ℂ) * (n : ℂ) ^ (-s)) (G s + (A : ℂ) / (s - 1))) →
    Tendsto (fun X : ℝ => (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n) / X) atTop (𝓝 A)

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}
    {χ : PrimeToIdeal q → ℂ} {A : ℝ}

/-- Continuations for the ideal series with all primes over the
modulus omitted. Z is the regular part of the untwisted function. -/
def IdealContinuations (χ : PrimeToIdeal q → ℂ) (A : ℝ) : Prop :=
  ∃ (U : Set ℂ) (Z L L' : ℂ → ℂ), IsOpen U ∧ {s : ℂ | 1 ≤ s.re} ⊆ U ∧
    DifferentiableOn ℂ Z U ∧ DifferentiableOn ℂ L U ∧ DifferentiableOn ℂ L' U ∧
    ∀ s : ℂ, 1 < s.re →
      HasSum (fun i : PrimeToIdeal q => (idealNorm i : ℂ) ^ (-s)) (Z s + (A : ℂ) / (s - 1)) ∧
      HasSum (fun i => χ i * (idealNorm i : ℂ) ^ (-s)) (L s) ∧
      HasSum (fun i => star (χ i) * (idealNorm i : ℂ) ^ (-s)) (L' s)

theorem hecke_means_of_continuations (ht : SimplePoleTauberian) (hχ : ∀ i, ‖χ i‖ = 1)
    (ha : 0 < A) (hc : IdealContinuations χ A) (z : ℂ)
    (hz : z ∈ ({0,1,Complex.I} : Set ℂ)) :
    Tendsto (fun X : ℝ => (∑ i ∈ normWindow q X, (1 + (z * χ i).re)) / X) atTop (𝓝 A) := by
  obtain ⟨U,Z,L,L',ho,hu,hZ,hL,hL',hs⟩ := hc
  let G (s : ℂ) := Z s + (z * L s + star z * L' s) / 2
  have hg : DifferentiableOn ℂ G U :=
    hZ.add ((((differentiableOn_const z).mul hL).add
      ((differentiableOn_const (star z)).mul hL')).div_const 2)
  have hres := ht (heckeCoeff χ z) A U G (heckeCoeff_zero χ z)
    (heckeCoeff_nonneg hχ hz) ha ho hu hg (fun s h => by
      obtain ⟨h₀,h₁,h₂⟩ := hs s h
      refine ⟨summable_norm_heckeCoeff z hχ h₀.summable,?_⟩
      unfold G
      rw [add_right_comm]
      exact hasSum_heckeCoeff z h₀ h₁ h₂)
  simpa only [← sum_heckeTerm_normWindow,heckeTerm] using hres

theorem hecke_cancellation_of_continuations (ht : SimplePoleTauberian)
    (hχ : ∀ i, ‖χ i‖ = 1) (ha : 0 < A) (hc : IdealContinuations χ A) :
    Tendsto (fun X : ℝ => (∑ i ∈ normWindow q X, χ i) / (X : ℂ)) atTop (𝓝 0) :=
  (tendsto_hecke_split (hecke_means_of_continuations ht hχ ha hc)).2

theorem hecke_coordinate_of_continuations (ht : SimplePoleTauberian)
    (hm : IdealMultiplicative χ) (hχ : ∀ i, ‖χ i‖ = 1)
    (ha : 0 < A) (hc : IdealContinuations χ A) :
    EulerCoordinate (fun P : PrimeAway q => Real.log (idealNorm (primeToIdealOfPrime P)))
      (fun P => χ (primeToIdealOfPrime P) / (idealNorm (primeToIdealOfPrime P) : ℂ)) 0 :=
  eulerCoordinate_hecke hm hχ (hecke_means_of_continuations ht hχ ha hc)

end Manin
