import QuadraticTwists.CorrelationWick

/-! # Four conditional mollifier–detector correlations in Lemma 16.2 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Intervals
open Finset Filter Topology Sieve TraceError ShortGaussian Gaussian Projection
open Transfer hiding c


variable (R : ℕ → Pair) (P : Finset ℕ)
  {x y ρ : Vector (fun k => (R k).F.d)} {m : ℝ}
section
variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

structure CorrelationRows (x y ρ : Vector (fun k => (R k).F.d)) (m : ℝ) : Prop where
  xu : WickRows x y (prod ρ (prod (LeftV R P) (LeftU R))) (c*m)
  xv : WickRows x y (prod ρ (prod (LeftV R P) (RightU R))) 0
  yu : WickRows x y (prod ρ (prod (RightV R P) (LeftU R))) 0
  yv : WickRows x y (prod ρ (prod (RightV R P) (RightU R))) (c*m)
structure ComponentRows (x y ρ : Vector (fun k => (R k).F.d)) (m : ℝ) : Prop where
  lp : MajorizedRows x y ρ (fun k => primesPart (first (R k))) m 4 (1.26^4)
  rp : MajorizedRows x y ρ (fun k => primesPart (second (R k))) m 4 (1.26^4)
  ls : MajorizedRows x y ρ (fun k => semi (first (R k))) m 3 (2.29^3)
  rs : MajorizedRows x y ρ (fun k => semi (second (R k))) m 3 (2.29^3)

variable (U : ℕ → Pair) (P : Finset ℕ)
    (E : PrimeEstimates) (H : SquareTrace.External) (F : Active.Fourier)
    (d : MixedInput.AdditiveDavenport)
    (hp : ∀ p ∈ P, Nat.Prime p)
    (hw : Tendsto (fun k => K (first (U k))) atTop atTop)
    (h₁ : ∀ k, (U k).D₁ = (U 0).D₁) (h₂ : ∀ k, (U k).D₂ = (U 0).D₂)
    (hf : ∀ k, forbidden (first (U k)) P = P) (hg : ∀ k, forbidden (second (U k)) P = P)
    (hω : ∀ k t, 0 < weight (U k).F t) (D : Ramanujan)
    (G : Cube P → ℝ) (hc : Continuous G) (hG : ∀ v, 0 ≤ G v) (M : MethodOfMoments)

include E H F d hp hw h₁ h₂ hf hg hω D hc

theorem four_rows :
    CorrelationRows U P (ShortGaussian.Z (Joint.left U) P (U 0).D₁)
      (ShortGaussian.Z (Joint.left U) P (U 0).D₂) (density P hp D G (Joint.left U)) (localMass P G) := by
  have hs (A : Instance) (h : forbidden A P = P) : A.D.q.primeFactors ⊆ P := by
    rw [forbidden_eq] at h
    exact fun p hm => h ▸ mem_union_right P hm
  have hx : (U 0).D₁.q.primeFactors ⊆ P := hs _ (hf 0)
  have hy : (U 0).D₂.q.primeFactors ⊆ P := hs _ (hg 0)
  have h := detector_correlations U E H.first H.hecke d hw h₁ h₂ P hp
  have t := detector_products U E H.first.petersson H.hecke d hw h₁ h₂ P
  have hu := detected_square U P (LeftU U) t.uu
  have hv := detected_square U P (RightU U) t.vv
  have l := LinearGaussian.correlation_rows (Joint.left U) P (U 0) E d hp hf hw h₁
    (fun k => (U k).admissible₁) hx hy
  have r := LinearGaussian.correlation_rows (Joint.right U) P (U 0) E d hp hg hw h₂
    (fun k => (U k).admissible₂) hx hy
  let A := fun k => (U k).D₁
  let B := fun k => (U k).D₂
  refine ⟨l A (v := c) h.xu H F hω D G hc hu,?_,?_,r B (v := c) h.yv H F hω D G hc hv⟩
  · have e := l B (v := 0) h.xv H F hω D G hc hv
    rw [zero_mul] at e
    exact e
  · have e := r A (v := 0) h.yu H F hω D G hc hu
    rw [zero_mul] at e
    exact e

include hG M

/-- Equation (14.3) for the conditional expectation in Lemma 16.2. -/
theorem four_window
    (I J : Set ℝ) (hi : I.OrdConnected) (hj : J.OrdConnected)
    (hz : 0 < localMass P G * (normalMass I * normalMass J)) :
    let x := ShortGaussian.Z (Joint.left U) P (U 0).D₁
    let y := ShortGaussian.Z (Joint.left U) P (U 0).D₂
    let ρ := density P hp D G (Joint.left U)
    let μ := restrictLaw (n := fun k => (U k).F.d) (fun k => uniform (U k).F)
      ρ (fun k i => mul_nonneg (hω k i).le (hG _)) (Gaussian.window x y I J)
    (∀ᶠ k in atTop, 0 < Gaussian.inside x y ρ I J k) ∧
    Cov U μ (LeftV U P) (LeftU U) c ∧ Cov U μ (LeftV U P) (RightU U) 0 ∧
    Cov U μ (RightV U P) (LeftU U) 0 ∧ Cov U μ (RightV U P) (RightU U) c := by
  intro x y ρ μ
  have hs (A : Instance) (h : forbidden A P = P) : A.D.q.primeFactors ⊆ P := by
    rw [forbidden_eq] at h
    exact fun p hm => h ▸ mem_union_right P hm
  have e := pure_rows U P E H.first.petersson H.hecke d hp hw h₁ h₂
    (hs _ (hf 0)) (hs _ (hg 0)) hω D G hc
  have h := lemma_16_1 U P E H F d hp (a := dl.a) (by linarith only [dl.pos,dl.lt]) (by norm_num; linarith only [dl.pos,dl.lt])
    hw h₁ h₂ hf hg hω D G hc hG M
  have t := four_rows U P E H F d hp hw h₁ h₂ hf hg hω D G hc
  let r : WindowData (n := fun k => (U k).F.d) x y ρ (localMass P G) :=
    ⟨fun k => uniform (U k).F,fun k i => mul_nonneg (hω k i).le (hG _),
      I,J,hi,hj,hz,h.plain.intervals⟩
  exact ⟨r.mass_pos,r.product_limit M t.xu h.firstSquare.rows e.uu,
    r.product_limit M (b := 0) (by rw [zero_mul]; exact t.xv) h.firstSquare.rows e.vv,
    r.product_limit M (b := 0) (by rw [zero_mul]; exact t.yu) h.secondSquare.rows e.uu,
    r.product_limit M t.yv h.secondSquare.rows e.vv⟩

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

include E H F d hp hw h₁ h₂ hf hg hω D hc
include hG M

/-- The remaining arithmetic input is independent of the choice of rectangle. -/
theorem window_of_components
    (hd : ComponentRows U (ShortGaussian.Z (Joint.left U) P (U 0).D₁)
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
  have h := four_rows U P E H F d hp hw h₁ h₂ hf hg hω D G hc
  exact reduced_window U P E H F d hp hw h₁ h₂ hf hg hω D G hc hG M
    ⟨h.xu,h.xv,h.yu,h.yv,hd.lp,hd.rp,hd.ls,hd.rs⟩ I J hi hj hz

end QuadraticTwists.Arithmetic.Joint.Intervals
