import QuadraticTwists.EvenTrace
import QuadraticTwists.DetectorGaussian

/-! # Transfer of nonnegative majorants to the short-sum moment problem -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Majorant
open Sieve TraceError Transfer ShortGaussian Finset Filter Topology Real Gaussian Projection Intervals

variable {n : ℕ → ℕ} {x y ρ U V W : Vector n} {m A B C : ℝ}

def Upper (x y ρ : Vector n) (m : ℝ) (U : Vector n) (A : ℝ) :=
  ∃ (f : Vector n) (t : ℝ), t ≤ A ∧ WickRows x y (prod ρ f) (t*m) ∧
    ∀ᶠ k in atTop, ∀ i, U k i ≤ f k i

theorem mix_high (hu : Upper x y ρ m U A) (hv : Upper x y ρ m V B)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : a*A + b*B ≤ C)
    (hw : ∀ k i, W k i ≤ a * U k i + b * V k i) : Upper x y ρ m W C := by
  obtain ⟨u,r,hr,hu,h₁⟩ := hu
  obtain ⟨v,s,hs,hv,h₂⟩ := hv
  refine ⟨fun k i => a*u k i+b*v k i,a*r+b*s,?_,?_,?_⟩
  · exact (add_le_add (mul_le_mul_of_nonneg_left hr ha.le)
      (mul_le_mul_of_nonneg_left hs hb.le)).trans hc
  · intro i j
    have ht := ((hu i j).const_mul a).add ((hv i j).const_mul b)
    simpa only [prod,mul_sum,mul_add,add_mul,← sum_add_distrib,mul_assoc,mul_comm,mul_left_comm]
      using ht
  · filter_upwards [h₁,h₂] with k h₁ h₂
    exact fun i => (hw k i).trans (add_le_add (mul_le_mul_of_nonneg_left (h₁ i) ha.le)
      (mul_le_mul_of_nonneg_left (h₂ i) hb.le))

theorem Upper.strict {d : ℕ} (h : Upper x y ρ m (fun k i => |U k i|^d) A)
    (ha : A < B) : MajorizedRows x y ρ U m d B := by
  obtain ⟨f,t,ht,hf,hg⟩ := h
  exact ⟨f,t,ht.trans_lt ha,hf,hg⟩

variable (J : ℕ → Instance)

variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

/-- The only interface needed by the finite majorant construction. -/
structure TransferRows (x y ρ : Vector (fun k => (J k).F.d)) (m : ℝ) : Prop where
  plain : WickRows x y ρ m
  positive : ∀ f : Vector (fun k => (J k).F.d), ∀ b : ℝ, TinyTrace J f (fun _ => b) →
    (∀ᶠ k in atTop, ∀ i, 0 ≤ f k i) → WickRows x y (prod ρ f) (b*m)

theorem transfer_rows (R : Pair) (P : Finset ℕ) (E : PrimeEstimates)
    (d : MixedInput.AdditiveDavenport) (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop) (hp : ∀ p ∈ P, Nat.Prime p)
    (h₁ : R.D₁.q.primeFactors ⊆ P) (h₂ : R.D₂.q.primeFactors ⊆ P)
    (hω : ∀ k i, 0 < weight (J k).F i) (D : Ramanujan) (G : Cube P → ℝ) (hc : Continuous G) :
    TransferRows J (Z J P R.D₁) (Z J P R.D₂) (Intervals.density P hp D G J) (localMass P G) := by
  constructor
  · intro i j
    rw [mul_comm (localMass P G)]
    simpa only [Intervals.density,mon,mean,localMass,mul_assoc] using
      moments J R P E d H hh hw hp h₁ h₂ hω D G hc i j
  intro f b ht hn a l
  have h := rows J R P E d hw hp h₁ h₂
  have test := propagate_tiny J R P hh hw h ht tendsto_const_nhds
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
  simpa only [mean,ShortGaussian.Z,prod,mon,Intervals.density,powers,PrimeMoment.monomial,localMass,
    mul_assoc,mul_comm,mul_left_comm] using he

end QuadraticTwists.Arithmetic.Joint.Majorant
