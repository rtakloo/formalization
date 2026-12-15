import QuadraticTwists.VaryProjectionWalk
import QuadraticTwists.EvenWick

/-! Wick insertions for signed detector products and positive majorants. -/

noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.VaryProjection.Trimmed
open Sieve Sieve.SmallProduct TraceError Projection Real Filter Topology Finset Gaussian Intervals
open ShortGaussian PrimeMoment VaryRows
open Transfer hiding c
variable (J : ℕ → Instance) (R : ℕ → Pair) (P : Finset ℕ)

variable (heq : ∀ k, K (first (R k)) = K (J k))
include heq

variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

variable (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (h : PrimeMoment.WickRows J P (fun k => trim (R k) P) (fun k => ShortGaussian.coeff (R k).D₁ (K (J k))) (fun k => ShortGaussian.coeff (R k).D₂ (K (J k))))
    (hω : ∀ k t, 0 < weight (J k).F t) (D : Ramanujan)
    (hp : ∀ p ∈ P, Nat.Prime p) (G : Cube P → ℝ) (hc : Continuous G)
    {f g : ∀ k, Fin (J k).F.d → ℝ} {v w : ℝ}

include hh hw h

theorem square_with_powers (hf : TraceLimit J (fun k i => f k i * f k i) v) (a b : ℕ) :
    BoundedRow J (fun k i => (f k i * powers J R P a b k i)^2) := by
  obtain ⟨z,hz,ht⟩ := hf
  have hs : LocalIndex P 1 := ⟨one_pos,fun p hp hd => (hp.not_dvd_one hd).elim⟩
  have he := propagate_detector J R P heq hh hw h hz ht (a*2) (b*2) 1 hs
  apply square_bounded J (fun k i => f k i * powers J R P a b k i)
    (c := v * (wick (a*2) * wick (b*2)))
  simpa only [eigen_one,one_mul,if_true,powers,monomial,pow_mul,mul_pow,pow_two,mul_assoc,mul_comm,mul_left_comm] using he

include H hω hc

theorem tested_detector (hf : TraceLimit J f v)
    (hb : ∀ a b, BoundedRow J (fun k i => f k i * powers J R P a b k i)) :
    Gaussian.WickRows (z J R P (fun k => (R k).D₁)) (z J R P (fun k => (R k).D₂)) (prod (density P hp D G J) f)
      (v * localMass P G) := by
  obtain ⟨z,hz,ht⟩ := hf
  intro a b
  have he := test_continuous J H hw hω hh D P hp _ _ (hb a b)
    (propagate_detector J R P heq hh hw h hz ht a b) G hc
  simpa only [mean,Trimmed.z,prod,mon,Intervals.density,powers,monomial,localMass,mul_assoc,mul_comm,mul_left_comm]
    using he

theorem first_detector (hf : TraceLimit J f 0)
    (hs : TraceLimit J (fun k i => f k i * f k i) v) :
    Gaussian.WickRows (z J R P (fun k => (R k).D₁)) (z J R P (fun k => (R k).D₂)) (prod (density P hp D G J) f) 0 := by
  have he := tested_detector J R P heq H hh hw h hω D hp G hc hf (fun a b =>
    first_bounded J _ hω H hw (square_with_powers J R P heq hh hw h hs a b))
  rwa [zero_mul] at he

theorem second_detector {u : ℝ} (hf : TraceLimit J (fun k i => f k i * f k i) v)
    (hg : TraceLimit J (fun k i => g k i * g k i) w)
    (ht : TraceLimit J (prod f g) u) :
    Gaussian.WickRows (z J R P (fun k => (R k).D₁)) (z J R P (fun k => (R k).D₂)) (prod (density P hp D G J) (prod f g))
      (u * localMass P G) := by
  apply tested_detector J R P heq H hh hw h hω D hp G hc ht
  intro a b
  have he := product_bounded J _ _ hω (square_with_powers J R P heq hh hw h hf a b)
    (square_with_powers J R P heq hh hw h hg 0 0)
  simpa only [prod,powers,monomial,pow_zero,mul_one,mul_assoc,mul_comm,mul_left_comm] using he


theorem transfer_rows :
    Majorant.TransferRows J (z J R P (fun k => (R k).D₁)) (z J R P (fun k => (R k).D₂)) (Intervals.density P hp D G J)
      (localMass P G) := by
  constructor
  · intro i j
    rw [mul_comm (localMass P G)]
    simpa only [Intervals.density,mon,mean,localMass,mul_assoc,monomial,z] using
      continuous_wick H hh hw h hω D hp i j G hc
  intro f b ht hn a l
  have test := propagate_tiny J R P heq hh hw h ht tendsto_const_nhds
  have hs : LocalIndex P 1 := ⟨one_pos,fun p hp hd => (hp.not_dvd_one hd).elim⟩
  have h₀ := test 0 0 1 hs
  have h₂' := test (a*2) (l*2) 1 hs
  simp only [eigen_one,one_mul,if_true,powers,PrimeMoment.monomial,pow_zero,mul_one] at h₀
  simp only [eigen_one,one_mul,if_true,powers,PrimeMoment.monomial,pow_mul,← mul_pow] at h₂'
  have hb : BoundedRow J (fun k i => f k i * powers J R P a l k i) := by
    let t := b*(wick 0*wick 0)+b*(wick (a*2)*wick (l*2))
    refine ⟨t+1,?_⟩
    filter_upwards [hn,(h₀.add h₂').eventually_lt_const (show t < t+1 by linarith)] with k hk hu
    refine le_trans ?_ hu.le
    simp only [mean,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_add,abs_mul,abs_of_nonneg (hk i)]
    apply mul_le_mul_of_nonneg_left _ (hω k i).le
    have he (z : ℝ) : |z| ≤ 1 + z^2 := by nlinarith [sq_nonneg (|z|-1),sq_abs z]
    exact (mul_le_mul_of_nonneg_left (he (powers J R P a l k i)) (hk i)).trans_eq
      (by rw [mul_add,mul_one]; rfl)
  have he := test_continuous J H hw hω hh D P hp _ _ hb (test a l) G hc
  simpa only [mean,Trimmed.z,prod,mon,Intervals.density,powers,PrimeMoment.monomial,localMass,
    mul_assoc,mul_comm,mul_left_comm] using he


end QuadraticTwists.Arithmetic.Joint.VaryProjection.Trimmed
