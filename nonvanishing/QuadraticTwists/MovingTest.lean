import QuadraticTwists.MovingLinear

/-! # Local tests against the moving linear insertion in §18 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Sieve Finset Real Filter Topology TraceError PrimeMoment ShortGaussian Transfer Gaussian
open LinearGaussian MeasureTheory

variable (J : ℕ → Instance) (P : Finset ℕ) {δ M a : ℝ}
    (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (hd : 0 ≤ δ) (hm : 0 < M) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) (ha : 0 < a)
    (ha' : a < (1-2*δ)/3) (hsig : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
include E hp hd hm hw hq ha ha' hsig
variable (H : SquareTrace.External) (F : Active.Fourier)

include H F

theorem bounded_square :
    BoundedRow J (fun k i => ((box (J k) P a).value i)^2) := by
  obtain ⟨C,_,hc⟩ := expectationTwo_bound J P ha hd hm E hp hw hq
  have hs : LocalIndex P 1 := ⟨one_pos,fun p h h' => (h.not_dvd_one h').elim⟩
  have hv := local_second J P E H F hp hd hm ha ha' hw hsig hq 1 hs
  simp only [eigen_one,one_mul,if_pos rfl] at hv
  refine ⟨C+1,?_⟩
  filter_upwards [hc,hv.eventually_lt_const zero_lt_one] with k hk ht
  simp only [abs_pow,sq_abs]
  exact (sub_lt_iff_lt_add'.mp ht).le.trans (add_le_add hk.2 le_rfl)

variable (hω : ∀ k t, 0 < weight (J k).F t) (D : Ramanujan)
    (G : Cube P → ℝ) (hg : Continuous G)
include hω D hg

theorem linear_mixed {y : ℕ → ℕ → ℝ} (hy : ∀ k p, |y k p| = |movingRow J k p|)
    (hr : WickRows J P (shortSet J P a) (movingRow J) y) (i j : ℕ) :
    Tendsto (fun k => mean (J k).F (fun t => G (coords P hp D (J k).F t) *
      ((box (J k) P a).value t * monomial J (shortSet J P a) (movingRow J) y i j k t))) atTop
        (𝓝 ((wick i * wick j) * (∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)))) := by
  have hv := bounded_square J P E hp hd hm hw hq ha ha' hsig H F
  have hs : LocalIndex P 1 := ⟨one_pos,fun p h h' => (h.not_dvd_one h').elim⟩
  have ht := local_wick H.first.petersson H.hecke hw hr (i*2) (j*2) 1 hs
  simp only [eigen_one,one_mul,if_true,monomial,pow_mul,← mul_pow] at ht
  have hb := product_bounded J (fun k => (box (J k) P a).value)
    (monomial J (shortSet J P a) (movingRow J) y i j) hω hv (square_bounded J _ ht)
  exact test_continuous J H.first.petersson hw hω H.hecke D P hp _ _ hb
    (linear_basis J P E hp hd hm hw hq ha ha' hsig H.first H.hecke hy hr i j) G hg

theorem linear_power (i : ℕ) :
    Tendsto (fun k => mean (J k).F (fun t => G (coords P hp D (J k).F t) *
      ((box (J k) P a).value t * (coord J P a).Z k t ^ i))) atTop
        (𝓝 (wick i * (∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)))) := by
  obtain ⟨y,hy,hr⟩ := balanced_rows J P E hp hd hm ha (by linarith) hw hq
  have ht := linear_mixed J P E hp hd hm hw hq ha ha' hsig H F hω D G hg hy hr i 0
  simpa only [monomial,pow_zero,mul_one,short_coordinate,show wick 0 = 1 by rfl] using ht

end QuadraticTwists.Arithmetic.Joint.LogTilt
