import QuadraticTwists.SmallProductModes
import QuadraticTwists.SmallProductDecay
import QuadraticTwists.SmallProductMeans

/-! # Theorem 20.3. Mixed Gaussian tests for moving conductors

Compare the inserted rectangle with its exact uninserted value.
Its limit follows from the sharp mixed means, so no limiting value of
the two conductor densities separately is needed. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve.SmallProduct
open Real Finset Filter Topology TraceError Joint Joint.PrimeMoment Joint.ShortGaussian
open Joint.VarySquare Joint.VaryRows Gaussian

theorem combine {x y u v w z : ℕ → ℝ} {a b : ℝ}
    (h₁ : Tendsto (fun k => x k - v k * y k) atTop (𝓝 0))
    (h₂ : Tendsto (fun k => u k - v k * z k) atTop (𝓝 0))
    (h₃ : Tendsto (fun k => y k - w k * z k) atTop (𝓝 0))
    {C : ℝ} (hv : ∀ k, |v k| ≤ C)
    (hu : Tendsto u atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 b)) :
    Tendsto x atTop (𝓝 (b*a)) := by
  have h := (h₁.add (LogTilt.bounded_mul_zero (Eventually.of_forall hv) h₃)).add
    (hw.mul (hu.sub h₂))
  rw [zero_add,zero_add,sub_zero] at h
  exact h.congr fun k => by ring

variable (U : ℕ → Pair) (P : Finset ℕ) {a : ℝ} {T : ℕ → Finset ℕ}
    {x y : ℕ → ℕ → ℝ}

def average (T : ℕ → Finset ℕ) (x y : ℕ → ℕ → ℝ) (a : ℝ) (r i j n : ℕ) :=
  mean (U n).F (fun t => eigen (U n).F t r *
    ((box (first (U n)) P a).value t * (box (second (U n)) P a).value t *
      monomial (Joint.left U) T x y i j n t))

def multiplier (r n : ℕ) :=
  if r = 1 then ∏ p ∈ P, (1-alpha (U n).D₁ p * alpha (U n).D₂ p) else 0

theorem local_remainder (hp : ∀ p ∈ P, Nat.Prime p)
    (H : SquareTrace.External) (F : QuadraticTwists.Active.Fourier)
    (ha : 0 < a) (ha' : a < 1/3)
    (hw : Tendsto (fun k => K (first (U k))) atTop atTop)
    (hi : Tendsto (fun k => log ((U k).D₁.q:ℝ) / log (K (first (U k)))) atTop (𝓝 0))
    (hj : Tendsto (fun k => log ((U k).D₂.q:ℝ) / log (K (first (U k)))) atTop (𝓝 0))
    (hT : ∀ k, T k ⊆ ShortGaussian.sets (Joint.left U) P k) (hb : RowBound x y)
    {r : ℕ} (hr : LocalIndex P r) (i j : ℕ) :
    Tendsto (fun n => average U P T x y a r i j n -
      multiplier U P r n * untested (U n) P (T n) (x n) (y n) i j a) atTop (𝓝 0) := by
  obtain ⟨S,γ,L,G,_,hG,hs,hγ,he,hc⟩ := MixedCorrection.moving_expansion U P hp hr H.hecke
  have hs' := fun s h => (hs s h).1
  have hg := weighted_coefficients P hG hs' hγ
  have hT' : ∀ k, T k ⊆ primes (Y (K (first (U k)))) := fun k => (hT k).trans sdiff_subset
  refine (VarySquare.mixed_remainder U P T x y i j S γ ha ha' H F hw hi hj hT' hb r hs'
    hg he).congr ?_
  intro n
  dsimp only
  have h := local_form (U n) P (x n) (y n) i j (hT n) a S (γ n) hs'
  dsimp only at h
  rw [h,hc]
  rfl

open QuadraticTwists.Exceptions

variable (hp : ∀ p ∈ P, Nat.Prime p) (I : Instance) (hI : I.D.q.primeFactors ⊆ P)
    (H : SquareTrace.External) (F : QuadraticTwists.Active.Fourier)
    (E : PrimeEstimates) (ho : OrderedAtOne) {C : ℝ} (hH : Ratio.Hadamard C)
    (hs : Siegel) (sw : SW) (he : EulerAtOne)
    (D : Transfer.Ramanujan) (hω : ∀ k i, 0 < weight (U k).F i)
    {A : ℝ} (hA : 0 < A) (ha : 0 < a) (ha' : a < 1/3)
    (hk : Tendsto (fun k => K (first (U k))) atTop atTop)
    (hi : Tendsto (fun k => log ((U k).D₁.q:ℝ) / log (K (first (U k)))) atTop (𝓝 0))
    (hj : Tendsto (fun k => log ((U k).D₂.q:ℝ) / log (K (first (U k)))) atTop (𝓝 0))
    (hq : ∀ᶠ k in atTop, ((analyticPair (U k) P hp).ψ.conductor:ℝ) ≤ (log (K (first (U k))))^A)

include hp hI E ho sw he hA ha hk hi hj hq

theorem untested_limit (hT : ∀ k, T k ⊆ ShortGaussian.sets (Joint.left U) P k)
    (hb : RowBound x y)
    (hL : ∀ᶠ k in atTop, T k ⊆ (box (first (U k)) P a).support ∧
      T k ⊆ (box (second (U k)) P a).support) (i j : ℕ) :
    Tendsto (fun n => untested (U n) P (T n) (x n) (y n) i j a -
      PrimeMoment.mixed (T n) (x n) (y n) i j 1 *
        untested (U n) P (T n) (x n) (y n) 0 0 a) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (decay I U P hp E sw hA hk hi hj hq ho he ha T hT (i+j))
  filter_upwards [hb,hL,hk.eventually (Y_top.eventually (eventually_ge_atTop 1))]
    with n hb' hL' hy
  rw [Real.norm_eq_abs]
  exact untested_comparison (U n) P (x n) (y n) i j (ambient_fits I P a (U n) hI)
    ha hy hL'.1 hL'.2 (fun p h => (PrimeSum.prime_bounds (mem_sdiff.mp (hT n h)).1).2) hb'

include H F hH hs D hω ha'

theorem all_rows (hT : ∀ k, T k ⊆ ShortGaussian.sets (Joint.left U) P k)
    (hb : RowBound x y)
    (hL : ∀ᶠ k in atTop, T k ⊆ (box (first (U k)) P a).support ∧
      T k ⊆ (box (second (U k)) P a).support) (hret : ReturnLimit T x y) :
    MixedTests U P T x y a := by
  intro i j s h
  have hzero : Tendsto (average U P T x y a s 0 0) atTop (𝓝 (if s = 1 then 1 else 0)) := by
    have hv := SmallProduct.mixed U P hp H F E ho hH hs D hω hA ha ha' hk hi hj
      (Eventually.of_forall fun k => (U k).admissible₁)
      (Eventually.of_forall fun k => (U k).admissible₂) hq s h
    apply hv.congr
    intro k
    simp only [average,monomial,pow_zero,mul_one]
  have hl := local_remainder U P hp H F ha ha' hk hi hj hT hb h
  have hu := untested_limit U P hp I hI E ho sw he hA ha hk hi hj hq hT hb hL i j
  have hv := combine (hl i j) (hl 0 0) hu
    (fun k => local_factor_bound (U k) P s) hzero (hret i j)
  simpa only [mul_ite,mul_one,mul_zero] using hv

/-- The mixed local tests for both short sums restricted to primes
unramified in the two twists. -/
theorem mixed_tests :
    MixedTests U P (fun k => trim (U k) P)
      (fun k => ShortGaussian.coeff (U k).D₁ (K (first (U k))))
      (fun k => ShortGaussian.coeff (U k).D₂ (K (first (U k)))) a := by
  have hr := VaryRows.rows U P hp E sw hA hk hi hj hq
  apply all_rows U P hp I hI H F E ho hH hs sw he D hω hA ha ha' hk hi hj hq
    (fun _ => sdiff_subset)
  · filter_upwards [hk.eventually (B_top.eventually (eventually_ge_atTop 1))] with k h p
    have hb (d : Twist) : |ShortGaussian.coeff d (K (first (U k))) p| ≤ 1/√(p:ℝ) :=
      (scale_bound d _ p).trans (div_le_self (by positivity) (one_le_sqrt.mpr h))
    exact ⟨hb _,hb _⟩
  · filter_upwards [short_trim U P hk ha] with k ht
    exact ⟨ht.1.trans (filter_subset _ _),ht.2.trans (filter_subset _ _)⟩
  exact fun i j => wick_limit hr.toDiffuse hr.self₁ hr.self₂ hr.cross i j

end QuadraticTwists.Arithmetic.Sieve.SmallProduct
