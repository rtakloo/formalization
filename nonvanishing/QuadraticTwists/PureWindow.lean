import QuadraticTwists.DetectorFive

/-! # Conditional detector means and products in Lemma 16.2 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Intervals
open Finset Filter Topology Sieve TraceError ShortGaussian Gaussian Projection
open Transfer hiding c


variable (R : ℕ → Pair) (P : Finset ℕ)
  {x y ρ : Vector (fun k => (R k).F.d)} {m : ℝ}
section
variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

structure RemainingRows (x y ρ : Vector (fun k => (R k).F.d)) (m : ℝ) : Prop where
  xu : WickRows x y (prod ρ (prod (LeftV R P) (LeftU R))) (c*m)
  xv : WickRows x y (prod ρ (prod (LeftV R P) (RightU R))) 0
  yu : WickRows x y (prod ρ (prod (RightV R P) (LeftU R))) 0
  yv : WickRows x y (prod ρ (prod (RightV R P) (RightU R))) (c*m)
  lp : MajorizedRows x y ρ (fun k => primesPart (first (R k))) m 4 (1.26^4)
  rp : MajorizedRows x y ρ (fun k => primesPart (second (R k))) m 4 (1.26^4)
  ls : MajorizedRows x y ρ (fun k => semi (first (R k))) m 3 (2.29^3)
  rs : MajorizedRows x y ρ (fun k => semi (second (R k))) m 3 (2.29^3)

theorem assemble (h : PureRows R x y ρ m) (d : RemainingRows R P x y ρ m) :
    DetectorRows R P x y ρ m :=
  ⟨h.u,h.v,h.uu,h.vv,h.uv,d.xu,d.xv,d.yu,d.yv,d.lp,d.rp,d.ls,d.rs⟩

/-- Equations (14.1) and (14.2) under the law of Lemma 16.2. -/
theorem pure_window (E : PrimeEstimates) (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (d : MixedInput.AdditiveDavenport) (hp : ∀ p ∈ P, Nat.Prime p)
    (hw : Tendsto (fun k => K (first (R k))) atTop atTop)
    (h₁ : ∀ k, (R k).D₁ = (R 0).D₁) (h₂ : ∀ k, (R k).D₂ = (R 0).D₂)
    (hx : (R 0).D₁.q.primeFactors ⊆ P) (hy : (R 0).D₂.q.primeFactors ⊆ P)
    (hω : ∀ k t, 0 < weight (R k).F t) (D : Ramanujan)
    (G : Cube P → ℝ) (hc : Continuous G) (hG : ∀ v, 0 ≤ G v) (M : MethodOfMoments)
    (I J : Set ℝ) (hi : I.OrdConnected) (hj : J.OrdConnected)
    (hz : 0 < localMass P G * (normalMass I * normalMass J)) :
    let X := ShortGaussian.Z (Joint.left R) P (R 0).D₁
    let Y := ShortGaussian.Z (Joint.left R) P (R 0).D₂
    let w := density P hp D G (Joint.left R)
    let μ := restrictLaw (n := fun k => (R k).F.d) (fun k => uniform (R k).F)
      w (fun k i => mul_nonneg (hω k i).le (hG _)) (Gaussian.window X Y I J)
    (∀ᶠ k in atTop, 0 < Gaussian.inside X Y w I J k) ∧
    Tendsto (fun k => (μ k).avg (LeftU R k)) atTop (𝓝 0) ∧
    Tendsto (fun k => (μ k).avg (RightU R k)) atTop (𝓝 0) ∧
    Cov R μ (LeftU R) (LeftU R) c ∧ Cov R μ (RightU R) (RightU R) c ∧
    Cov R μ (LeftU R) (RightU R) 0 := by
  intro X Y w μ
  have h := pure_rows R P E H hh d hp hw h₁ h₂ hx hy hω D G hc
  have hn : ∀ k i, 0 ≤ w k i := fun k i => mul_nonneg (hω k i).le (hG _)
  have ht : WickRows X Y w (localMass P G) := by
    intro a b
    rw [mul_comm (localMass P G)]
    simpa only [X,Y,w,density,mon,mean,localMass,mul_assoc] using
      moments (Joint.left R) (R 0) P E d H hh hw hp hx hy hω D G hc a b
  let p : Laws (fun k => (R k).F.d) := fun k => uniform (R k).F
  let r : WindowData X Y w (localMass P G) := ⟨p,hn,I,J,hi,hj,hz,ht.positive p M hn⟩
  refine ⟨r.mass_pos,r.first_limit M h.u h.uu ht,r.first_limit M h.v h.vv ht,?_,?_,?_⟩
  · change r.Limit (prod (LeftU R) (LeftU R)) c
    rw [show prod (LeftU R) (LeftU R) = square (LeftU R) by funext k i; exact (pow_two _).symm]
    exact r.square_limit M h.uu
  · change r.Limit (prod (RightU R) (RightU R)) c
    rw [show prod (RightU R) (RightU R) = square (RightU R) by funext k i; exact (pow_two _).symm]
    exact r.square_limit M h.vv
  · exact r.product_limit M (b := 0) (by rw [zero_mul]; exact h.uv) h.uu h.vv

end

variable (U : ℕ → Pair) (P : Finset ℕ)
    (E : PrimeEstimates) (H : SquareTrace.External) (F : Active.Fourier)
    (d : MixedInput.AdditiveDavenport)
    (hp : ∀ p ∈ P, Nat.Prime p)
    (hw : Tendsto (fun k => K (first (U k))) atTop atTop)
    (h₁ : ∀ k, (U k).D₁ = (U 0).D₁) (h₂ : ∀ k, (U k).D₂ = (U 0).D₂)
    (hf : ∀ k, forbidden (first (U k)) P = P) (hg : ∀ k, forbidden (second (U k)) P = P)
    (hω : ∀ k t, 0 < weight (U k).F t) (D : Ramanujan)
    (G : Cube P → ℝ) (hc : Continuous G) (hG : ∀ v, 0 ≤ G v) (M : MethodOfMoments)

include E H F d hp hw h₁ h₂ hf hg hω D hc hG M

/-- The remaining arithmetic input is independent of the choice of rectangle. -/
theorem reduced_window
    (hd : RemainingRows U P (ShortGaussian.Z (Joint.left U) P (U 0).D₁)
      (ShortGaussian.Z (Joint.left U) P (U 0).D₂) (density P hp D G (Joint.left U)) (localMass P G))
    (I J : Set ℝ) (hi : I.OrdConnected) (hj : J.OrdConnected)
    (hz : 0 < localMass P G * (normalMass I * normalMass J)) :
    let x := ShortGaussian.Z (Joint.left U) P (U 0).D₁
    let y := ShortGaussian.Z (Joint.left U) P (U 0).D₂
    let ρ := density P hp D G (Joint.left U)
    let μ := restrictLaw (n := fun k => (U k).F.d) (fun k => uniform (U k).F)
      ρ (fun k i => mul_nonneg (hω k i).le (hG _)) (Gaussian.window x y I J)
    ProjectedEstimates U μ P ∧
    (∀ᶠ k in atTop, (μ k).moment 3 (Joint.row (U k) (μ k) P).t ≤ 10^3) ∧
    (∀ᶠ k in atTop, Gaussian.inside x y ρ I J k / 10^16 <
      ∑ i ∈ Gaussian.window x y I J k ∩ (U k).simultaneous, ρ k i) := by
  have hs (A : Instance) (h : forbidden A P = P) : A.D.q.primeFactors ⊆ P := by
    rw [forbidden_eq] at h
    exact fun p hm => h ▸ mem_union_right P hm
  have he := pure_rows U P E H.first.petersson H.hecke d hp hw h₁ h₂
    (hs _ (hf 0)) (hs _ (hg 0)) hω D G hc
  exact conditional_window U P E H F d hp hw h₁ h₂ hf hg hω D G hc hG M
    (assemble U P he hd) I J hi hj hz

end QuadraticTwists.Arithmetic.Joint.Intervals
