import QuadraticTwists.VarySquareStable
import QuadraticTwists.VaryLinear

/-! # The varying square diagonal in §20.3, adapting MovingDiagonal -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.VarySquare
open LogTilt
open Sieve Finset Real Filter Topology TraceError PrimeMoment ShortGaussian Gaussian Transfer

variable (J : ℕ → Instance) (P : Finset ℕ) {δ M a : ℝ}
    (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (hd : 0 ≤ δ) (hm : 0 < M) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) (ha : 0 < a)
include E hp hd hm hw hq ha

variable (ha' : a < (1-2*δ)/3) (hsig : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (H : SquareTrace.External) (F : Active.Fourier)
    {x y : ℕ → ℕ → ℝ} (hy : RowBound x y)
    (hr : ReturnLimit (shortSet J P a) x y)
include ha' hsig H F hy hr

theorem square_deviation (i j r : ℕ) (h : LocalIndex P r) :
    Tendsto (fun k => mean (J k).F (fun t => eigen (J k).F t r * ((box (J k) P a).value t ^ 2 *
      monomial J (shortSet J P a) x y i j k t)) -
      (wick i * wick j) * (if r = 1 then expectationTwo (box (J k) P a) else 0))
      atTop (𝓝 0) := by
  obtain ⟨S,γ,G,hG,hs,hg,he,_⟩ := local_expansion P hp h H.hecke
  let u := fun k => γ (J k)
  have ht (l m : ℕ) := moving_remainder J P a x y l m hd hm hw hq ha ha' hsig H F hy r S u hs
    ⟨G,hG,fun k s _ => hg _ s⟩ (fun k => he (J k))
  have hz := ht 0 0
  simp only [monomial,pow_zero,mul_one] at hz
  have hb := local_second J P E H F hp hd hm ha ha' hw hsig hq r h
  have hs' := sum_stability J P i j E hp hd hm hw hq ha hy S u hs (fun k => hg (J k))
  have hv : Tendsto (ret J P i j a x y) atTop (𝓝 (wick i * wick j)) :=
    hr i j
  obtain ⟨C,_,hc⟩ := expectationTwo_bound J P ha hd hm E hp hw hq
  have hn : ∀ᶠ k in atTop, |if r = 1 then expectationTwo (box (J k) P a) else (0:ℝ)| ≤ C := by
    filter_upwards [hc] with k hk
    split
    · rw [abs_of_nonneg hk.1]; exact hk.2
    · rw [abs_zero]; exact hk.1.trans hk.2
  have hv' := hv.sub_const (wick i * wick j)
  rw [sub_self] at hv'
  have hh := ((ht i j).add hs').add ((hv.mul (hb.sub hz)).add (bounded_mul_zero hn hv'))
  simp only [sub_zero,mul_zero,add_zero] at hh
  apply hh.congr
  intro k
  dsimp only [expectationTwo,box]
  ring

end QuadraticTwists.Arithmetic.Joint.VarySquare
