import QuadraticTwists.RankConstruction
import QuadraticTwists.SimpleZeroBridge

/-! # The mixed trace estimate of §21.1

`RankReduction.equation_rank_of_inputs` bounds the differentiated error
of one instance and one pair of orders.  The obligation `MixedTrace` of
`SimpleZeroBridge` asks for the same bound along a sequence of instances
whose weight tends to infinity, for every pair of orders of one parity.
The two differ only by the passage to the sequence: the thresholds of
the instance become eventual conditions, the sign of the functional
equation is the one assumed of the sequence, and the orders of
`Rank.indices` share the parity of `n`, which is what the cancellation
of the zero frequency needs.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve Filter Topology Real Finset Aggregate
open Arithmetic.RankReduction

/-- The lattice counting of §8 for the differentiated stationary terms,
for every pair of orders and every pair of exponents: the §21 analogue
of `Reduction.Separated`, and the one obligation of §21.1 that is not
discharged here. -/
def RankSeparated : Prop :=
  ∀ (j l : ℕ) (η δ : ℝ), 0 < η → 0 < δ → Separated j l η δ

/-- The orders of `Rank.indices n` share the parity of `n`. -/
theorem sign_index {n m : ℕ} (hm : m ∈ Rank.indices n) : (-1:ℂ)^n = (-1:ℂ)^m := by
  have h0 (c : ℕ) : (-1:ℂ)^(c%2) = (-1:ℂ)^c := by
    calc _ = (-1:ℂ)^(c%2) * ((-1:ℂ)^2)^(c/2) := by norm_num
      _ = _ := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
  rw [← h0 n,← h0 m,(Finset.mem_filter.mp hm).2]

/-- **The mixed trace estimate of §21.1.** -/
theorem mixed_all (J : ℕ → Instance) (H : SplitInputs)
    (Hi : Arithmetic.StationaryPhase.Rank.Inputs) (h : Arithmetic.Cost.DivisorBound)
    (hsep : RankSeparated) (hw : Tendsto (fun k => K (J k)) atTop atTop) (n : ℕ)
    (hsgn : ∀ᶠ k in atTop, sign (J k).F (J k).D = (-1:ℂ)^n) :
    MixedTrace J n := by
  intro j hj i hi η t hη ht
  have hpar : Even (j+i) := by
    have h₁ := (Finset.mem_filter.mp hj).2
    have h₂ := (Finset.mem_filter.mp hi).2
    rw [Nat.even_add,Nat.even_iff,Nat.even_iff]
    omega
  obtain ⟨C,K₀,hC,hcon⟩ := equation_rank_of_inputs (η := η) (ε := t) (j := j) (l := i)
    hη ht H Hi h hpar (hsep j i η (t/2) hη (by positivity))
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
