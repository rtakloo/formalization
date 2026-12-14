import QuadraticTwists.DetectorShift

/-! # Mixed mollifier–detector insertions with every fixed pair of short powers -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LinearGaussian
open Sieve Finset Real Filter Topology TraceError PrimeMoment ShortGaussian Projection Gaussian
open Transfer hiding c

variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]
variable (J : ℕ → Instance) (P : Finset ℕ) (R : Pair)
    (E : PrimeEstimates) (d : MixedInput.AdditiveDavenport)
    (hp : ∀ p ∈ P, Nat.Prime p) (hP : ∀ k, forbidden (J k) P = P)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hd : ∀ k, (J k).D = (J 0).D) (hsig : ∀ k, sign (J k).F (J k).D = 1)
    (h₁ : R.D₁.q.primeFactors ⊆ P) (h₂ : R.D₂.q.primeFactors ⊆ P)
    (L : ℕ → Twist) {v : ℝ}
    (hv : ∀ s : ℕ, LocalIndex P s → Tendsto (fun k => mean (J k).F
      (fun t => eigen (J k).F t s * (V (J k) P t * UAt (J k) (L k) t)))
      atTop (𝓝 (if s = 1 then v else 0)))

include E d hp hP hw hd hsig h₁ h₂ hv


theorem shifted_test (H : FirstMoment.External) (hh : SecondStart.Hecke)
    (i j s : ℕ) (hs : LocalIndex P s) :
    Tendsto (fun k => mean (J k).F (fun t => eigen (J k).F t s *
      ((V (J k) P t * UAt (J k) (L k) t) * (Z J P R.D₁ k t ^ i * Z J P R.D₂ k t ^ j))))
      atTop (𝓝 (if s = 1 then v*(wick i*wick j) else 0)) := by
  have hr := rows J R P E d hw hp h₁ h₂
  have hlim := wick_limit hr.toDiffuse hr.self₁ hr.self₂ hr.cross i j
  obtain ⟨C,hC,hbase⟩ := mixed_base J P E hp hP hw hd hsig H hh hs (i+j)
  have hmain := (hv s hs).mul hlim
  rw [ite_mul,zero_mul] at hmain
  refine hmain.congr_dist ?_
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (error_decay J P hw E hp (i+j) C)
  filter_upwards [hbase,hw.eventually (B_top.eventually (eventually_ge_atTop 1)),
    hw.eventually (Y_top.eventually (eventually_ge_atTop 1))] with k hk hb hy
  have hs' (p : ℕ) (h : p ∈ sets J P k) : (p:ℝ) ≤ Y (K (J k)) :=
    (PrimeSum.prime_bounds (mem_sdiff.mp h).1).2
  have hrow (D : Twist) (p : ℕ) (_ : p ∈ sets J P k) :
      |ShortGaussian.row J D k p| ≤ 1/√(p:ℝ) :=
    (scale_bound D _ p).trans (div_le_self (by positivity) (one_le_sqrt.mpr hb))
  let g := fun t => eigen (J k).F t s * (V (J k) P t * UAt (J k) (L k) t)
  have he := expansion (e := C * rate (K (J k))) (hr.prime k) hy hs' hh (hrow R.D₁) (hrow R.D₂)
    (mul_nonneg hC.le (exp_pos _).le) (J k).F g (mean (J k).F g) i j
  rw [Real.dist_eq,abs_sub_comm]
  have hb' : ∀ n, Reach (sets J P k) (Y (K (J k))) (i+j) 0 n →
      |mean (J k).F (fun t => g t * eigen (J k).F t n) -
        (if n = 1 then mean (J k).F g else 0)| ≤ C * rate (K (J k)) / √(n:ℝ) := by
    intro n hn
    by_cases hn' : n = 1
    · subst n
      simp only [eigen_one,mul_one,if_true,sub_self,abs_zero]
      exact div_nonneg (mul_nonneg hC.le (exp_pos _).le) (sqrt_nonneg _)
    rw [if_neg hn',sub_zero]
    exact hk (L k) n hn hn'
  simpa only [ShortGaussian.Z,g,mul_assoc] using he hb'

theorem correlation_rows (H : SquareTrace.External) (F : Active.Fourier)
    (hω : ∀ k t, 0 < weight (J k).F t) (D : Ramanujan)
    (G : Cube P → ℝ) (hg : Continuous G)
    (hu : BoundedRow J (fun k t => (UAt (J k) (L k) t)^2)) :
    Gaussian.WickRows (Z J P R.D₁) (Z J P R.D₂)
      (prod (Intervals.density P hp D G J) (fun k i => V (J k) P i * UAt (J k) (L k) i))
      (v * Intervals.localMass P G) := by
  intro i j
  have hs : LocalIndex P 1 := ⟨one_pos,fun p hp hd => (hp.not_dvd_one hd).elim⟩
  have hsq := Offset.square_basis J P R E d hp hP hw (a := dl.a) (by linarith only [dl.pos,dl.lt])
    (by norm_num; linarith only [dl.pos,dl.lt]) hd hsig h₁ h₂ H F (i*2) (j*2) 1 hs
  simp only [eigen_one,one_mul,if_true,pow_mul,← mul_pow] at hsq
  let W := fun k t => V (J k) P t * (Z J P R.D₁ k t ^ i * Z J P R.D₂ k t ^ j)
  have hw' := square_bounded J W hsq
  have hb : BoundedRow J (fun k t => (V (J k) P t * UAt (J k) (L k) t) *
      (Z J P R.D₁ k t ^ i * Z J P R.D₂ k t ^ j)) := by
    simpa only [W,mul_assoc,mul_left_comm,mul_comm] using product_bounded J W _ hω hw' hu
  have he := test_continuous J H.first.petersson hw hω H.hecke D P hp _ _ hb
    (shifted_test J P R E d hp hP hw hd hsig h₁ h₂ L hv H.first H.hecke i j) G hg
  simpa only [mean,prod,mon,Intervals.density,Intervals.localMass,mul_assoc,mul_left_comm,mul_comm] using he

end QuadraticTwists.Arithmetic.Joint.LinearGaussian
