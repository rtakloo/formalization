import QuadraticTwists.SharpLimits
import QuadraticTwists.LocalExpansion
import QuadraticTwists.TestedSecond
import QuadraticTwists.LocalLog

/-! # The local second moment in §10

Here the local Hecke index r is fixed, but the conductor may vary and
may be divisible by primes in the test. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open TraceError Finset Filter Topology Real

variable (J : ℕ → Instance) (P : Finset ℕ) {δ M a : ℝ}

theorem local_diagonal (J : Instance) (P : Finset ℕ) {a : ℝ} (ha : 0 < a) :
    let B := box J P a
    factor J P * (Cq J * B.normalizer + Squarefree.logTerm B.p B.X) / B.normalizer^2 -
      (B.sizeRatio * (B.C / log (K J)) + B.logRatio) =
      B.sizeRatio * ((Cq J - log (K J * (J.D.q:ℝ))) / log (K J)) := by
  intro B
  have hn := (B.normalizer_pos (valid J P ha)).ne'
  have hk := (Real.log_pos (weight_gt J)).ne'
  have hc : B.C = log (K J * (J.D.q:ℝ)) := rfl
  have hfac : B.c = factor J P := rfl
  have hw : K B.J = K J := rfl
  rw [Box.sizeRatio,Box.logRatio,hfac,hw,hc]
  field_simp
  ring

/-- With normalization L M / (2H), the only main term occurs at
the constant polynomial. The comparison term can vary along the sequence. -/
theorem local_second (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (hp : ∀ p ∈ P, Nat.Prime p)
    (hd : 0 ≤ δ) (hm : 0 < M) (ha : 0 < a) (ha' : a < (1-2*δ)/3)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
    (r : ℕ) (hr : LocalIndex P r) :
    Tendsto (fun k => let B := box (J k) P a
      mean (J k).F (fun i => eigen (J k).F i r * (B.value i)^2) -
        (if r = 1 then B.sizeRatio * (B.C / log (K (J k))) + B.logRatio else 0))
      atTop (𝓝 0) := by
  obtain ⟨S,γ,G,_,hS,hγ,he,hc⟩ := local_expansion P hp hr H.hecke
  let L : ℝ := 1 + ∑ s ∈ S, (s:ℝ)
  have hl : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hm' (s : ℕ) (h : s ∈ S) : LocalIndex P s ∧ (s:ℝ) ≤ L :=
    ⟨hS _ h,(single_le_sum (f := fun n : ℕ => (n:ℝ)) (fun _ _ => by positivity) h).trans
      (le_add_of_nonneg_left zero_le_one)⟩
  have hu := sharp_insertion_normalized J P H F hd hm ha ha' hw hs hq hl S γ hγ
  have ht := (normalizers J P E hp hd hm ha hw hq).1.mul (constant_limit J hd hm hw hq)
  have hv := log_vanish J P S γ E hp ha hd hm hγ hw hq
  have hh := (((ht.const_mul (if r = 1 then (1:ℝ) else 0))).sub hv).add hu
  simp only [mul_zero,sub_zero,add_zero] at hh
  refine hh.congr' (Eventually.of_forall fun k => ?_)
  dsimp only
  rw [tested_second_mean _ P ha H.hecke r S (γ (J k)) hm' (he (J k)), hc]
  split
  · rw [← local_diagonal (J k) P ha]
    ring
  · ring

end QuadraticTwists.Arithmetic.Sieve
