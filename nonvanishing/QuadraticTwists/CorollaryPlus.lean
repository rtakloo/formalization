import QuadraticTwists.PlusCounts

/-! # Corollary 1.3 in the cuspidal and full holomorphic plus spaces -/
noncomputable section
namespace QuadraticTwists.Arithmetic.PlusSpace
open Moments Filter Topology Joint Sieve TraceError Transfer

theorem dimension_top (J : ℕ → Instance) (T : Inputs (fun k => (J k).F))
    (hw : Tendsto (fun k => K (J k)) atTop atTop) :
    Tendsto (fun k => ((J k).F.d:ℝ)) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hw.eventually (eventually_ge_atTop (24*b+1)),
    (dimension T).eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)] with k hk ht
  change 1/2 < 12/(K (J k)-1)*((J k).F.d:ℝ) at ht
  rw [div_mul_eq_mul_div] at ht
  linarith only [hk,(lt_div_iff₀ (sub_pos.mpr (weight_gt (J k)))).mp ht]

theorem corollary_1_3 (R : ℕ → Pair) (S : ℕ → System)
    (B : ∀ k, (S k).Data (R k))
    (E : PrimeEstimates) (H : SquareTrace.External) (F : Active.Fourier) (D : Ramanujan)
    (hω : ∀ k i, 0 < weight (R k).F i)
    {L : ∀ k, Fin (R k).F.d → ℝ} {A : ℤ → ℝ}
    (heich : EichlerSelberg (fun k => (R k).F) A)
    (hsym : SymmetricSquare (fun k => (R k).F) L)
    (hw : Tendsto (fun k => K (left R k)) atTop atTop)
    (h₁ : ∀ k, (R k).D₁ = (R 0).D₁) (h₂ : ∀ k, (R k).D₂ = (R 0).D₂)
    (d : MixedInput.AdditiveDavenport) :
    Lower (fun k => (Nat.card ((S k).cuspGood (R k)):ℝ) / Nat.card (S k).cusp) (1/10^16) ∧
    Lower (fun k => (Nat.card ((S k).allGood (R k)):ℝ) / Nat.card (S k).lines) (1/10^16) := by
  have hp := (theorem_1_1 R E H F D hω heich hsym hw h₁ h₂ d).1
  have ht := dimension_top (left R) (from_formulas (left R) H.first.petersson hw hω heich hsym) hw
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

end QuadraticTwists.Arithmetic.PlusSpace
