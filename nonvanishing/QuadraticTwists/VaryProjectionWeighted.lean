import QuadraticTwists.VaryProjectionShift
import QuadraticTwists.VaryProjectionInsert
import QuadraticTwists.VarySquarePair

/-! Mixed short powers against mollifier-detector products. -/

noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.VaryProjection.Trimmed
open Sieve Sieve.SmallProduct TraceError Projection Real Filter Topology Finset Gaussian Intervals
open ShortGaussian PrimeMoment VaryRows
open Transfer hiding c
open LinearGaussian
variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]
variable (J : ℕ → Instance) (P : Finset ℕ) (R : ℕ → Pair)
    (E : PrimeEstimates)
    (hp : ∀ p ∈ P, Nat.Prime p) (hT : ∀ k, trim (R k) P ⊆ sets J P k)
    (hP : ∀ k, Disjoint (trim (R k) P) (J k).D.q.primeFactors)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hd : Tendsto (fun k => log ((J k).D.q:ℝ) / log (K (J k))) atTop (𝓝 0)) (hsig : ∀ k, sign (J k).F (J k).D = 1)
    (hr : PrimeMoment.WickRows J P (fun k => trim (R k) P)
      (fun k => ShortGaussian.coeff (R k).D₁ (K (J k)))
      (fun k => ShortGaussian.coeff (R k).D₂ (K (J k))))
    (L : ℕ → Twist) {v : ℝ}
    (hv : ∀ s : ℕ, LocalIndex P s → Tendsto (fun k => mean (J k).F
      (fun t => eigen (J k).F t s * (V (J k) P t * UAt (J k) (L k) t)))
      atTop (𝓝 (if s = 1 then v else 0)))

include E hp hT hP hw hd hsig hr hv


theorem shifted_test (H : FirstMoment.External) (hh : SecondStart.Hecke)
    (i j s : ℕ) (hs : LocalIndex P s) :
    Tendsto (fun k => mean (J k).F (fun t => eigen (J k).F t s *
      ((V (J k) P t * UAt (J k) (L k) t) * (z J R P (fun k => (R k).D₁) k t ^ i * z J R P (fun k => (R k).D₂) k t ^ j))))
      atTop (𝓝 (if s = 1 then v*(wick i*wick j) else 0)) := by
  have hlim := wick_limit hr.toDiffuse hr.self₁ hr.self₂ hr.cross i j
  obtain ⟨C,hC,hbase⟩ := mixed_base J P _ E hp hT hP hw hd hsig H hh hs (i+j)
  have hmain := (hv s hs).mul hlim
  rw [ite_mul,zero_mul] at hmain
  refine hmain.congr_dist ?_
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (error_decay J P hw E hp (i+j) C)
  filter_upwards [hbase,hw.eventually (B_top.eventually (eventually_ge_atTop 1)),
    hw.eventually (Y_top.eventually (eventually_ge_atTop 1))] with k hk hb hy
  have hs' (p : ℕ) (h : p ∈ trim (R k) P) : (p:ℝ) ≤ Y (K (J k)) :=
    (PrimeSum.prime_bounds (mem_sdiff.mp (hT k h)).1).2
  have hrow (D : Twist) (p : ℕ) (_ : p ∈ trim (R k) P) :
      |ShortGaussian.coeff D (K (J k)) p| ≤ 1/√(p:ℝ) :=
    (scale_bound D _ p).trans (div_le_self (by positivity) (one_le_sqrt.mpr hb))
  let g := fun t => eigen (J k).F t s * (V (J k) P t * UAt (J k) (L k) t)
  have he := expansion (e := C * rate (K (J k))) (hr.prime k) hy hs' hh (hrow (R k).D₁) (hrow (R k).D₂)
    (mul_nonneg hC.le (exp_pos _).le) (J k).F g (mean (J k).F g) i j
  rw [Real.dist_eq,abs_sub_comm]
  have hb' : ∀ n, Reach (trim (R k) P) (Y (K (J k))) (i+j) 0 n →
      |mean (J k).F (fun t => g t * eigen (J k).F t n) -
        (if n = 1 then mean (J k).F g else 0)| ≤ C * rate (K (J k)) / √(n:ℝ) := by
    intro n hn
    by_cases hn' : n = 1
    · subst n
      simp only [eigen_one,mul_one,if_true,sub_self,abs_zero]
      exact div_nonneg (mul_nonneg hC.le (exp_pos _).le) (sqrt_nonneg _)
    rw [if_neg hn',sub_zero]
    exact hk (L k) n hn hn'
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by positivity : 0 ≤ (∑ p ∈ trim (R k) P, 1/(p:ℝ)) + ((i+j:ℕ):ℝ))
    (add_le_add (sum_le_sum_of_subset_of_nonneg (hT k) (fun _ _ _ => by positivity)) le_rfl)
    (i+j)) (mul_nonneg hC.le (exp_pos _).le))
  simpa only [z,g,mul_assoc] using he hb' 

theorem correlation_rows (H : SquareTrace.External)
    (hSq : VarySquare.SquareTests J P (fun k => trim (R k) P)
      (fun k => ShortGaussian.coeff (R k).D₁ (K (J k)))
      (fun k => ShortGaussian.coeff (R k).D₂ (K (J k))) dl.a)
    (hω : ∀ k t, 0 < weight (J k).F t) (D : Ramanujan)
    (G : Cube P → ℝ) (hg : Continuous G)
    (hu : BoundedRow J (fun k t => (UAt (J k) (L k) t)^2)) :
    Gaussian.WickRows (z J R P (fun k => (R k).D₁)) (z J R P (fun k => (R k).D₂))
      (prod (Intervals.density P hp D G J) (fun k i => V (J k) P i * UAt (J k) (L k) i))
      (v * Intervals.localMass P G) := by
  intro i j
  have hs : LocalIndex P 1 := ⟨one_pos,fun p hp hd => (hp.not_dvd_one hd).elim⟩
  have hsq := hSq (i*2) (j*2) 1 hs
  simp only [eigen_one,one_mul,if_true,monomial,pow_mul,← mul_pow] at hsq
  let W := fun k t => V (J k) P t * (z J R P (fun k => (R k).D₁) k t ^ i * z J R P (fun k => (R k).D₂) k t ^ j)
  have hw' := square_bounded J W hsq
  have hb : BoundedRow J (fun k t => (V (J k) P t * UAt (J k) (L k) t) *
      (z J R P (fun k => (R k).D₁) k t ^ i * z J R P (fun k => (R k).D₂) k t ^ j)) := by
    simpa only [W,mul_assoc,mul_left_comm,mul_comm] using product_bounded J W _ hω hw' hu
  have he := test_continuous J H.first.petersson hw hω H.hecke D P hp _ _ hb
    (shifted_test J P R E hp hT hP hw hd hsig hr L hv H.first H.hecke i j) G hg
  simpa only [mean,prod,mon,Intervals.density,Intervals.localMass,mul_assoc,mul_left_comm,mul_comm] using he


end QuadraticTwists.Arithmetic.Joint.VaryProjection.Trimmed
