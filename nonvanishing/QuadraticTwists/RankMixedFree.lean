import QuadraticTwists.RankFree
import QuadraticTwists.RankMixedBound

/-! # The mixed trace estimate of §21.1, with §8 proved

`RankMixedBound.mixed_all` uses its `RankSeparated` premise only to
call `equation_rank_of_inputs`. Replacing that call by
`equation_rank_of_inputs_free` removes the premise: what remains is the
Mellin contour input of §§6-9.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve Filter Topology Real Finset Aggregate
open Arithmetic.RankReduction

/-- **The mixed trace estimate of §21.1, with no separation premise.** -/
theorem mixed_all_free (J : ℕ → Instance) (H : SplitInputs)
    (Hi : Arithmetic.StationaryPhase.Rank.Inputs) (Hm : Arithmetic.MellinBounds.Inputs)
    (h : Arithmetic.Cost.DivisorBound)
    (hw : Tendsto (fun k => K (J k)) atTop atTop) (n : ℕ)
    (hsgn : ∀ᶠ k in atTop, sign (J k).F (J k).D = (-1:ℂ)^n) :
    MixedTrace J n := by
  intro j hj i hi η t hη ht
  have hpar : Even (j+i) := by
    have h₁ := (Finset.mem_filter.mp hj).2
    have h₂ := (Finset.mem_filter.mp hi).2
    rw [Nat.even_add,Nat.even_iff,Nat.even_iff]
    omega
  obtain ⟨C,K₀,hC,hcon⟩ := equation_rank_of_inputs_free (η := η) (ε := t) (j := j) (l := i)
    hη ht H Hi Hm h hpar
  refine ⟨C,hC,?_⟩
  filter_upwards [hw.eventually_ge_atTop K₀, hsgn] with k hk hs
  intro R hFits
  have hsj : sign (J k).F (J k).D = (-1:ℂ)^j := hs.trans (sign_index hj)
  have hsi : sign (J k).F (J k).D = (-1:ℂ)^i := hs.trans (sign_index hi)
  have hthird : ((J k).D.q:ℝ)^(4/3:ℝ)*R ≤ K (J k)^(2/3:ℝ) :=
    hFits.2.2.trans (Real.rpow_le_rpow_of_exponent_le (weight_gt _).le (by linarith))
  have hb := hcon (J k) hk R ⟨hsj,hsi,hFits.1,hFits.2.1,hthird⟩
  rw [← RankFirst.value_eq J j k, ← RankFirst.value_eq J i k]
  exact hb

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
