import QuadraticTwists.DetectorGaussian

/-! # The five pure detector Wick identities in Lemma 16.2 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Intervals
open Finset Filter Topology Sieve TraceError ShortGaussian Gaussian Projection
open Transfer hiding c


variable (R : ℕ → Pair) (P : Finset ℕ)
  {x y ρ : Vector (fun k => (R k).F.d)} {m : ℝ}
variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

structure PureRows (x y ρ : Vector (fun k => (R k).F.d)) (m : ℝ) : Prop where
  u : WickRows x y (prod ρ (LeftU R)) 0
  v : WickRows x y (prod ρ (RightU R)) 0
  uu : WickRows x y (prod ρ (square (LeftU R))) (c*m)
  vv : WickRows x y (prod ρ (square (RightU R))) (c*m)
  uv : WickRows x y (prod ρ (prod (LeftU R) (RightU R))) 0

theorem gram_trace (J : ℕ → Instance) (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (A B : ℕ → Twist) (ha : ∀ k, A k = A 0) (hb : ∀ k, B k = B 0)
    {z : ℝ} (hz : z^2 = z) (h : WindowMoments (A 0) (B 0) z) :
    TraceLimit J (fun k i => UAt (J k) (A k) i * UAt (J k) (B k) i) (z*c) := by
  refine ⟨_,small_second J H hh hw A B,?_⟩
  exact (scalar_limit J _ _ hw hz h).congr fun k => by rw [ha k,hb k]

theorem pure_rows (E : PrimeEstimates) (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (d : MixedInput.AdditiveDavenport) (hp : ∀ p ∈ P, Nat.Prime p)
    (hw : Tendsto (fun k => K (first (R k))) atTop atTop)
    (h₁ : ∀ k, (R k).D₁ = (R 0).D₁) (h₂ : ∀ k, (R k).D₂ = (R 0).D₂)
    (hx : (R 0).D₁.q.primeFactors ⊆ P) (hy : (R 0).D₂.q.primeFactors ⊆ P)
    (hω : ∀ k t, 0 < weight (R k).F t) (D : Ramanujan)
    (G : Cube P → ℝ) (hc : Continuous G) :
    PureRows R (ShortGaussian.Z (Joint.left R) P (R 0).D₁)
      (ShortGaussian.Z (Joint.left R) P (R 0).D₂)
      (density P hp D G (Joint.left R)) (localMass P G) := by
  have hu : TraceLimit (Joint.left R) (LeftU R) 0 :=
    ⟨_,small_first (Joint.left R) H hw,tendsto_const_nhds⟩
  have hv : TraceLimit (Joint.left R) (RightU R) 0 :=
    ⟨_,small_first (Joint.right R) H hw,tendsto_const_nhds⟩
  let A := fun k => (R k).D₁
  let B := fun k => (R k).D₂
  have ha := gram_trace (Joint.left R) H hh hw A A h₁ h₁ (by norm_num : (1:ℝ)^2=1)
    (self_windows (A 0) E)
  have hb := gram_trace (Joint.left R) H hh hw B B h₂ h₂ (by norm_num : (1:ℝ)^2=1)
    (self_windows (B 0) E)
  have ht := gram_trace (Joint.left R) H hh hw A B h₁ h₂ (by norm_num : (0:ℝ)^2=0)
    (pair_windows (R 0) d)
  rw [one_mul] at ha hb
  rw [zero_mul] at ht
  have h := rows (Joint.left R) (R 0) P E d hw hp hx hy
  have huu : TraceLimit (Joint.left R) (prod (LeftU R) (LeftU R)) c := ha
  have hvv : TraceLimit (Joint.left R) (prod (RightU R) (RightU R)) c := hb
  have huv : TraceLimit (Joint.left R) (prod (LeftU R) (RightU R)) 0 := ht
  refine ⟨first_detector _ _ _ H hh hw h hω D hp G hc hu huu,
    first_detector _ _ _ H hh hw h hω D hp G hc hv hvv,?_,?_,?_⟩
  · rw [show square (LeftU R) = prod (LeftU R) (LeftU R) by funext k i; exact pow_two _]
    exact second_detector _ _ _ H hh hw h hω D hp G hc huu huu huu
  · rw [show square (RightU R) = prod (RightU R) (RightU R) by funext k i; exact pow_two _]
    exact second_detector _ _ _ H hh hw h hω D hp G hc hvv hvv hvv
  · simpa only [zero_mul] using second_detector _ _ _ H hh hw h hω D hp G hc huu hvv huv

end QuadraticTwists.Arithmetic.Joint.Intervals
