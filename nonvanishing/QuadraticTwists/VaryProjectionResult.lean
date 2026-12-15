import QuadraticTwists.VaryProjectionPair
import QuadraticTwists.CorollaryPlus
import QuadraticTwists.SmallProductPolylog

/-! §20.3, moving counterparts of Theorem 1.1 and Corollary 1.3.
Also handles strict simultaneous size at b_h for arbitrary h tending to infinity. -/

noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.VaryProjection
open Sieve Sieve.SmallProduct TraceError Projection Real Filter Topology Finset
open Transfer PlusSpace Moments

variable (R : ℕ → Pair) (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (D : Ramanujan)
    (ho : OrderedAtOne) {C : ℝ} (hH : Exceptions.Ratio.Hadamard C)
    (hs : Siegel) (sw : SW) {A : ℝ} (hA : 0 < A)
    (hk : Tendsto (fun k => K (left R k)) atTop atTop)
    (hω : ∀ k i, 0 < weight (R k).F i)
    {L : ∀ k, Fin (R k).F.d → ℝ} {B : ℤ → ℝ}
    (heich : EichlerSelberg (fun k => (R k).F) B)
    (hsym : SymmetricSquare (fun k => (R k).F) L)

include E H F D ho hH hs sw hA hk hω heich hsym

theorem simultaneous_and_plus
    (hi : Tendsto (fun k => log ((R k).D₁.q:ℝ) / log (K (left R k))) atTop (𝓝 0))
    (hj : Tendsto (fun k => log ((R k).D₂.q:ℝ) / log (K (left R k))) atTop (𝓝 0))
    (hq : ∀ᶠ k in atTop, ((Exceptions.pairChar (R k).D₁.χ (R k).D₂.χ).conductor:ℝ) ≤
      (log (K (left R k)))^A)
    :
    (BothProbabilities R (fun k => (R k).simultaneous) ∧
    (∀ ε : ℝ, 0 < ε → BothProbabilities R (fun k => pairSize (R k) ε)) ∧
    (∀ h : ℕ → ℝ, Tendsto h atTop atTop → BothProbabilities R
      (fun k => above (left R k) (h k) ∩ above (right R k) (h k)))) ∧
    ∀ (S : ℕ → System), (∀ k, (S k).Data (R k)) →
    Lower (fun k => (Nat.card ((S k).cuspGood (R k)):ℝ) / Nat.card (S k).cusp) (1/10^16) ∧
    Lower (fun k => (Nat.card ((S k).allGood (R k)):ℝ) / Nat.card (S k).lines) (1/10^16) := by
  have ht₀ := pair R E H F D ho hH hs sw hA hk hi hj hq
    (from_formulas (left R) H.first.petersson hk hω heich hsym)
  refine ⟨ht₀,?_⟩
  intro S B
  have hp := ht₀.1
  have ht := dimension_top (left R) (from_formulas (left R) H.first.petersson hk hω heich hsym) hk
  have hc : Lower (fun k => (Nat.card ((S k).cuspGood (R k)):ℝ) / (R k).F.d) (1/10^16) := by
    intro x hx
    filter_upwards [hp x hx] with k hk
    rw [System.cusp_success (B k) H.first]
    exact lt_of_lt_of_le hk (min_le_left _ _)
  have hs (k) := System.totals (B k) D
  constructor
  · intro x hx
    filter_upwards [hc x hx] with k hk
    rwa [(hs k).1]
  · exact Plus.full_space (d := fun k => (R k).F.d)
      (D := fun k => Nat.card (S k).lines)
      (u := fun k => Nat.card ((S k).cuspGood (R k)))
      (U := fun k => Nat.card ((S k).allGood (R k)))
      ht (fun k => (hs k).2.1) (fun k => (hs k).2.2.1) (fun k => (hs k).2.2.2) hc


theorem individual_polylog
    (hi : ∀ᶠ k in atTop, ((R k).D₁.q:ℝ) ≤ (log (K (left R k)))^A)
    (hj : ∀ᶠ k in atTop, ((R k).D₂.q:ℝ) ≤ (log (K (left R k)))^A) :
    (BothProbabilities R (fun k => (R k).simultaneous) ∧
    (∀ ε : ℝ, 0 < ε → BothProbabilities R (fun k => pairSize (R k) ε)) ∧
    (∀ h : ℕ → ℝ, Tendsto h atTop atTop → BothProbabilities R
      (fun k => above (left R k) (h k) ∩ above (right R k) (h k)))) ∧
    ∀ (S : ℕ → System), (∀ k, (S k).Data (R k)) →
    Lower (fun k => (Nat.card ((S k).cuspGood (R k)):ℝ) / Nat.card (S k).cusp) (1/10^16) ∧
    Lower (fun k => (Nat.card ((S k).allGood (R k)):ℝ) / Nat.card (S k).lines) (1/10^16) := by
  exact simultaneous_and_plus R E H F D ho hH hs sw (show 0 < 2*A by positivity) hk hω heich hsym
    (polylog_subpower hk (fun n => by exact_mod_cast (R n).D₁.positive) hi)
    (polylog_subpower hk (fun n => by exact_mod_cast (R n).D₂.positive) hj)
    (polylog_product R ∅ (by simp) hi hj)

end QuadraticTwists.Arithmetic.Joint.VaryProjection
