import QuadraticTwists.GrowingPair
import QuadraticTwists.MovingSize
import QuadraticTwists.AbsoluteLeakage

noncomputable section
namespace QuadraticTwists.Exceptions.ListCharacters.Batch
open Arithmetic Arithmetic.Sieve Arithmetic.Transfer Arithmetic.TraceError Arithmetic.Instance
open Filter Topology Real Finset
open scoped Classical

variable (b : ℕ → Batch) (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (T : Inputs (fun k => (b k).F)) (D : Ramanujan)
    {N : ℕ} (hN : 0 < N) {δ M a : ℝ} (hd : 0 ≤ δ) (hm : 0 < M)
    (ha : 0 < a) (ha' : a < (1-2*δ)/4)
    (hk : Tendsto (fun n => (b n).k) atTop atTop)
    (hq : ∀ᶠ n in atTop, ∀ i, (((b n).twist i).q:ℝ) ≤ M*(b n).k^δ)

include E H F D hN hd hm ha ha' hk hq

theorem one_column (h : ℕ → ℝ) (hh : Tendsto h atTop atTop) (i : ∀ n, Fin (b n).count) :
    Tendsto (fun n => (μ b T N n).avg (V b N a n (i n))) atTop (𝓝 1) ∧
    (∃ Q : ℕ → ℝ, Tendsto Q atTop (𝓝 (1 + (1+δ)/a)) ∧
      ∀ᶠ n in atTop, (μ b T N n).avg (fun x => V b N a n (i n) x ^ 2) ≤ Q n) ∧
    Tendsto (fun n => (μ b T N n).avg (miss b h N a n (i n))) atTop (𝓝 0) := by
  let J := fun n => (b n).single (i n)
  let P := places N
  let ν := μ b T N
  have hs : ∀ᶠ n in atTop, sign (J n).F (J n).D = 1 :=
    Eventually.of_forall fun n => (b n).admissible _
  have hc : ∀ᶠ n in atTop, ((J n).D.q : ℝ) ≤ M*K (J n)^δ := hq.mono fun n hn => hn _
  have ha3 : a < (1-2*δ)/3 := by linarith
  have hr := assemble J ν P E (places_prime N) hd hm ha hk hc
    (clipped_moments J E H F T D hN hd hm ha ha3 hk hs hc)
  obtain ⟨U,hu,hU⟩ := conductor J hm hk hc
  obtain ⟨Q,hQ,hb⟩ := upper_square J ν P ha hr hu hU
  refine ⟨mean_limit J ν P ha hr,⟨Q,hQ,hb⟩,?_⟩
  obtain ⟨B,hB,hdom⟩ := clip_domination J H.hecke D T hN
  have ht := smoothing_of_domination J _ ν P hB hdom
    (Joint.LogTilt.size_smoothing J P E H (places_prime N) hd hm ha ha3 hk hc T.pos D h hh F hs)
  exact absolute_leakage_limit J ν P ht hQ hb

end QuadraticTwists.Exceptions.ListCharacters.Batch
