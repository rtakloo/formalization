import QuadraticTwists.MovingStability

/-! # The varying diagonal in §18 and a nonnegative correction -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Sieve Finset Real Filter Topology TraceError PrimeMoment ShortGaussian Gaussian Transfer

def ceilingTwo (δ a : ℝ) := 1+(1+δ)/a
def pad (J : ℕ → Instance) (P : Finset ℕ) (δ a : ℝ) (k : ℕ) :=
  max (ceilingTwo δ a - expectationTwo (box (J k) P a)) 0
def padded (J : ℕ → Instance) (P : Finset ℕ) (δ a : ℝ) (k : ℕ) (t : Fin (J k).F.d) :=
  (box (J k) P a).value t ^ 2 + pad J P δ a k

variable (J : ℕ → Instance) (P : Finset ℕ) {δ M a : ℝ}
    (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (hd : 0 ≤ δ) (hm : 0 < M) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) (ha : 0 < a)
include E hp hd hm hw hq ha

theorem padded_limit :
    Tendsto (fun k => expectationTwo (box (J k) P a) + pad J P δ a k)
      atTop (𝓝 (ceilingTwo δ a)) := by
  obtain ⟨U,hU,hu⟩ := conductor J hm hw hq
  obtain ⟨h₁,h₂⟩ := normalizers J P E hp hd hm ha hw hq
  have ht := ((h₁.mul hU).add h₂).max (tendsto_const_nhds (x := ceilingTwo δ a))
  rw [show 1/a * (1+δ) + 1 = ceilingTwo δ a by unfold ceilingTwo; ring,max_self] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards with k
    exact sub_le_iff_le_add'.mp (le_max_left _ _)
  filter_upwards [hu,h₁.eventually_const_lt (by positivity : (0:ℝ)<1/a)] with k hk hk'
  unfold pad
  rw [add_max,add_sub_cancel,add_zero,max_comm]
  exact max_le_max (add_le_add (mul_le_mul_of_nonneg_left hk hk'.le) le_rfl) le_rfl

variable (ha' : a < (1-2*δ)/3) (hsig : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (H : SquareTrace.External) (F : Active.Fourier)
    {y : ℕ → ℕ → ℝ} (hy : ∀ k p, |y k p| = |movingRow J k p|)
    (hr : WickRows J P (shortSet J P a) (movingRow J) y)
include ha' hsig H F hy hr

theorem square_deviation (i j r : ℕ) (h : LocalIndex P r) :
    Tendsto (fun k => mean (J k).F (fun t => eigen (J k).F t r * ((box (J k) P a).value t ^ 2 *
      monomial J (shortSet J P a) (movingRow J) y i j k t)) -
      (wick i * wick j) * (if r = 1 then expectationTwo (box (J k) P a) else 0))
      atTop (𝓝 0) := by
  obtain ⟨S,γ,G,hG,hs,hg,he,_⟩ := local_expansion P hp h H.hecke
  let u := fun k => γ (J k)
  have ht (l m : ℕ) := moving_remainder J P a y l m hd hm hw hq ha ha' hsig H F hy r S u hs
    ⟨G,hG,fun k s _ => hg _ s⟩ (fun k => he (J k))
  have hz := ht 0 0
  simp only [monomial,pow_zero,mul_one] at hz
  have hb := local_second J P E H F hp hd hm ha ha' hw hsig hq r h
  have hs' := sum_stability J P i j E hp hd hm hw hq ha hy S u hs (fun k => hg (J k))
  have hv : Tendsto (ret J P i j a y) atTop (𝓝 (wick i * wick j)) :=
    wick_limit hr.toDiffuse hr.self₁ hr.self₂ hr.cross i j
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

theorem padded_basis (i j r : ℕ) (h : LocalIndex P r) :
    Tendsto (fun k => mean (J k).F (fun t => eigen (J k).F t r * (padded J P δ a k t *
      monomial J (shortSet J P a) (movingRow J) y i j k t))) atTop
      (𝓝 (if r = 1 then ceilingTwo δ a * (wick i * wick j) else 0)) := by
  let z := if r = 1 then wick i * wick j else 0
  have ht := local_wick H.first.petersson H.hecke hw hr i j r h
  have hu := ht.sub_const z
  rw [show (if r = 1 then wick i * wick j else 0) - z = 0 from sub_self _] at hu
  obtain ⟨C,_,hc⟩ := expectationTwo_bound J P ha hd hm E hp hw hq
  have hn : ∀ᶠ k in atTop, |pad J P δ a k| ≤ ceilingTwo δ a := by
    filter_upwards [hc] with k hk
    rw [pad,abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ hk.1) (by unfold ceilingTwo; positivity)
  have hv := square_deviation J P E hp hd hm hw hq ha ha' hsig H F hy hr i j r h
  have hh := (hv.add (bounded_mul_zero hn hu)).add ((padded_limit J P E hp hd hm hw hq ha).mul_const z)
  rw [zero_add,zero_add,show ceilingTwo δ a * z = _ from
    (show ceilingTwo δ a * z = if r = 1 then ceilingTwo δ a * (wick i * wick j) else 0 by
      unfold z; split <;> simp)] at hh
  apply hh.congr
  intro k
  dsimp only [z,mean,padded]
  rw [mul_sub,Finset.mul_sum]
  have he : (wick i * wick j) * (if r = 1 then expectationTwo (box (J k) P a) else 0) =
      expectationTwo (box (J k) P a) * (if r = 1 then wick i * wick j else 0) := by
    split <;> ring
  rw [he]
  have hv' (x y p e c : ℝ) : x-e*c+(y-p*c)+(e+p)*c = x+y := by ring
  rw [hv',← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

end QuadraticTwists.Arithmetic.Joint.LogTilt
