import QuadraticTwists.UnionCount

/-! # Fixed lists and unrestricted growing prefixes at the threshold b_h (§19) -/
noncomputable section
namespace QuadraticTwists.Arithmetic.FixedList
open Sieve Transfer TraceError Filter Topology

variable {X : ℕ → Population} (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (d : MixedInput.AdditiveDavenport) (D : Ramanujan)
    (hw : Tendsto (length X) atTop atTop) (h : ℕ → ℝ) (hh : Tendsto h atTop atTop)
    (hω : ∀ k i, 0 < weight (X k) i)
    {L : ∀ k, Fin (X k).d → ℝ} {A : ℤ → ℝ}
    (heich : EichlerSelberg X A) (hsym : SymmetricSquare X L)

include E H F d D hw hh heich hsym

/-- The finite-list bound holds also for the empty list. -/
theorem theorem_19_1_fixed {n : ℕ} (U : Series X (Fin n)) :
    (n:ℝ)/(n+3) ≤ liminf (probability (X := X) (fun k => tilted (X k) 1 (hω k)) (hit U h)) atTop ∧
    (n:ℝ)/(n+3) ≤ liminf (probability (X := X) (fun k => uniform (X k)) (hit U h)) atTop := by
  rcases Nat.eq_zero_or_pos n with hn|hn
  · subst n
    have hz (μ : ∀ k, Law (X k).d) : (0:ℝ) ≤ liminf (probability (X := X) μ (hit U h)) atTop :=
      lower_liminf (X := X) μ _ fun _ hp => Eventually.of_forall fun k =>
        hp.trans_le ((weights X μ).mass_nonneg _ k)
    simp only [Nat.cast_zero,zero_div]
    exact ⟨hz _,hz _⟩
  exact finite_union E H F d
    (from_formulas (U.atIndex ⟨0,hn⟩) H.first.petersson hw hω heich hsym) D hw h hh U

/-- No rate is required for either divergence. The list itself is fixed. -/
theorem theorem_19_1_growing (U : Series X ℕ) (t : ℕ → ℕ) (ht : Tendsto t atTop atTop) (s : ℕ) :
    Tendsto (probability (X := X) (fun k => tilted (X k) 1 (hω k)) (many U h t s)) atTop (𝓝 1) ∧
    Tendsto (probability (X := X) (fun k => uniform (X k)) (many U h t s)) atTop (𝓝 1) :=
  growing E H F d (from_formulas (U.atIndex 0) H.first.petersson hw hω heich hsym)
    D hw h hh U t ht s

end QuadraticTwists.Arithmetic.FixedList
