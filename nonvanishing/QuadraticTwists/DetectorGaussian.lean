import QuadraticTwists.DetectorSmall

/-! # Wick moments with one and two detector factors, for continuous tests -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.ShortGaussian
open Sieve TraceError Transfer PrimeMoment Finset Filter Topology Real Gaussian Projection Intervals

variable (J : ℕ → Instance) (R : Pair) (P : Finset ℕ)

variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

def TraceLimit (g : ∀ k, Fin (J k).F.d → ℝ) (v : ℝ) :=
  ∃ z : ℕ → ℝ, SmallTrace J g z ∧ Tendsto z atTop (𝓝 v)

variable (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (h : PrimeMoment.WickRows J P (sets J P) (row J R.D₁) (row J R.D₂))
    (hω : ∀ k t, 0 < weight (J k).F t) (D : Ramanujan)
    (hp : ∀ p ∈ P, Nat.Prime p) (G : Cube P → ℝ) (hc : Continuous G)
    {f g : ∀ k, Fin (J k).F.d → ℝ} {v w : ℝ}

include hh hw h

theorem square_with_powers (hf : TraceLimit J (fun k i => f k i * f k i) v) (a b : ℕ) :
    BoundedRow J (fun k i => (f k i * powers J R P a b k i)^2) := by
  obtain ⟨z,hz,ht⟩ := hf
  have hs : LocalIndex P 1 := ⟨one_pos,fun p hp hd => (hp.not_dvd_one hd).elim⟩
  have he := propagate_detector J R P hh hw h hz ht (a*2) (b*2) 1 hs
  apply square_bounded J (fun k i => f k i * powers J R P a b k i)
    (c := v * (wick (a*2) * wick (b*2)))
  simpa only [eigen_one,one_mul,if_true,powers,monomial,pow_mul,mul_pow,pow_two,mul_assoc,mul_comm,mul_left_comm] using he

include H hω hc

theorem tested_detector (hf : TraceLimit J f v)
    (hb : ∀ a b, BoundedRow J (fun k i => f k i * powers J R P a b k i)) :
    Gaussian.WickRows (Z J P R.D₁) (Z J P R.D₂) (prod (density P hp D G J) f)
      (v * localMass P G) := by
  obtain ⟨z,hz,ht⟩ := hf
  intro a b
  have he := test_continuous J H hw hω hh D P hp _ _ (hb a b)
    (propagate_detector J R P hh hw h hz ht a b) G hc
  simpa only [mean,Z,prod,mon,Intervals.density,powers,monomial,localMass,mul_assoc,mul_comm,mul_left_comm]
    using he

theorem first_detector (hf : TraceLimit J f 0)
    (hs : TraceLimit J (fun k i => f k i * f k i) v) :
    Gaussian.WickRows (Z J P R.D₁) (Z J P R.D₂) (prod (density P hp D G J) f) 0 := by
  have he := tested_detector J R P H hh hw h hω D hp G hc hf (fun a b =>
    first_bounded J _ hω H hw (square_with_powers J R P hh hw h hs a b))
  rwa [zero_mul] at he

theorem second_detector {u : ℝ} (hf : TraceLimit J (fun k i => f k i * f k i) v)
    (hg : TraceLimit J (fun k i => g k i * g k i) w)
    (ht : TraceLimit J (prod f g) u) :
    Gaussian.WickRows (Z J P R.D₁) (Z J P R.D₂) (prod (density P hp D G J) (prod f g))
      (u * localMass P G) := by
  apply tested_detector J R P H hh hw h hω D hp G hc ht
  intro a b
  have he := product_bounded J _ _ hω (square_with_powers J R P hh hw h hf a b)
    (square_with_powers J R P hh hw h hg 0 0)
  simpa only [prod,powers,monomial,pow_zero,mul_one,mul_assoc,mul_comm,mul_left_comm] using he

end QuadraticTwists.Arithmetic.Joint.ShortGaussian
