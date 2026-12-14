import QuadraticTwists.SemiMajorant
import QuadraticTwists.CorrelationWindow

/-! # Lemma 16.2 at the exponent of the intersection argument -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Intervals
open Finset Filter Topology Sieve TraceError ShortGaussian Gaussian Projection
open Transfer hiding c

variable (U : ℕ → Pair) (P : Finset ℕ)
    (E : PrimeEstimates) (H : SquareTrace.External) (F : Active.Fourier)
    (d : MixedInput.AdditiveDavenport)
    (hp : ∀ p ∈ P, Nat.Prime p)
    (hw : Tendsto (fun k => K (first (U k))) atTop atTop)
    (h₁ : ∀ k, (U k).D₁ = (U 0).D₁) (h₂ : ∀ k, (U k).D₂ = (U 0).D₂)
    (hf : ∀ k, forbidden (first (U k)) P = P) (hg : ∀ k, forbidden (second (U k)) P = P)
    (hω : ∀ k t, 0 < weight (U k).F t) (D : Ramanujan)
    (G : Cube P → ℝ) (hc : Continuous G) (hG : ∀ v, 0 ≤ G v) (M : MethodOfMoments)

include E d hp hw h₁ h₂ hf hg hω D hc

section
variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

theorem component_rows (T : Petersson.Inputs) (hh : SecondStart.Hecke) :
    ComponentRows U (ShortGaussian.Z (Joint.left U) P (U 0).D₁)
      (ShortGaussian.Z (Joint.left U) P (U 0).D₂) (density P hp D G (Joint.left U)) (localMass P G) := by
  have hs (A : Instance) (h : forbidden A P = P) : A.D.q.primeFactors ⊆ P := by
    rw [forbidden_eq] at h
    exact fun p hm => h ▸ mem_union_right P hm
  have hx : (U 0).D₁.q.primeFactors ⊆ P := hs _ (hf 0)
  have hy : (U 0).D₂.q.primeFactors ⊆ P := hs _ (hg 0)
  have a := Majorant.transfer_rows (Joint.left U) (U 0) P E d T hh hw hp hx hy hω D G hc
  have b := Majorant.transfer_rows (Joint.right U) (U 0) P E d T hh hw hp hx hy hω D G hc
  have h4 : 3*(0.91:ℝ)^2 < 1.26^4 := by norm_num
  have h3 : (2.04:ℝ)^3 < 2.29^3 := by norm_num
  exact ⟨Majorant.Upper.strict (Majorant.prime_fourth E T hh hw a h₁) h4,
    Majorant.Upper.strict (Majorant.prime_fourth (J := Joint.right U) E T hh hw b h₂) h4,
    Majorant.Upper.strict (Majorant.combined E T hh D hw a h₁) h3,
    Majorant.Upper.strict (Majorant.combined (J := Joint.right U) E T hh D hw b h₂) h3⟩

end

include H F hG M

section
variable [dl : DetectorLength]

/-- Lemma 16.2 for every fixed exponent strictly between zero and one third.
The positive rectangle mass makes the conditional probability well-defined eventually. -/
theorem lemma_16_2
    (I J : Set ℝ) (hi : I.OrdConnected) (hj : J.OrdConnected)
    (hz : 0 < localMass P G * (normalMass I * normalMass J)) :
    let x := ShortGaussian.Z (Joint.left U) P (U 0).D₁
    let y := ShortGaussian.Z (Joint.left U) P (U 0).D₂
    let ρ := density P hp D G (Joint.left U)
    let μ := restrictLaw (n := fun k => (U k).F.d) (fun k => uniform (U k).F)
      ρ (fun k i => mul_nonneg (hω k i).le (hG _)) (Gaussian.window x y I J)
    (∀ᶠ k in atTop, 0 < Gaussian.inside x y ρ I J k) ∧
    ProjectedEstimates U μ P ∧
    (∀ᶠ k in atTop, (μ k).moment 3 (Joint.row (U k) (μ k) P).t ≤ 10^3) := by
  intro x y ρ μ
  have hd := component_rows U P E d hp hw h₁ h₂ hf hg hω D G hc H.first.petersson H.hecke
  have h := lemma_16_1 U P E H F d hp (a := dl.a) (by linarith only [dl.pos,dl.lt]) (by linarith only [dl.pos,dl.lt])
    hw h₁ h₂ hf hg hω D G hc hG M
  let r : WindowData (n := fun k => (U k).F.d) x y ρ (localMass P G) :=
    ⟨fun k => uniform (U k).F,fun k i => mul_nonneg (hω k i).le (hG _),
      I,J,hi,hj,hz,h.plain.intervals⟩
  have hs (A : Instance) (h : forbidden A P = P) : A.D.q.primeFactors ⊆ P := by
    rw [forbidden_eq] at h
    exact fun p hm => h ▸ mem_union_right P hm
  have hpure := pure_rows U P E H.first.petersson H.hecke d hp hw h₁ h₂
    (hs _ (hf 0)) (hs _ (hg 0)) hω D G hc
  have t := four_rows U P E H F d hp hw h₁ h₂ hf hg hω D G hc
  have hn := assemble U P hpure ⟨t.xu,t.xv,t.yu,t.yv,hd.lp,hd.rp,hd.ls,hd.rs⟩
  have e := projection U P r M h hn
  exact ⟨r.mass_pos,e,(components U μ P e).mono fun _ hk => hk.cubic⟩

end

/-- All projection conclusions and a fixed positive simultaneous threshold. -/
theorem lemma_16_2_fixed
    (I J : Set ℝ) (hi : I.OrdConnected) (hj : J.OrdConnected)
    (hz : 0 < localMass P G * (normalMass I * normalMass J)) :
    let x := ShortGaussian.Z (Joint.left U) P (U 0).D₁
    let y := ShortGaussian.Z (Joint.left U) P (U 0).D₂
    let ρ := density P hp D G (Joint.left U)
    let μ := restrictLaw (n := fun k => (U k).F.d) (fun k => uniform (U k).F)
      ρ (fun k i => mul_nonneg (hω k i).le (hG _)) (Gaussian.window x y I J)
    (∀ᶠ k in atTop, 0 < Gaussian.inside x y ρ I J k) ∧
    ProjectedEstimates U μ P ∧
    (∀ᶠ k in atTop, (μ k).moment 3 (Joint.row (U k) (μ k) P).t ≤ 10^3) ∧
    PairData (fun k => Joint.row (U k) (μ k) P) ∧
    (∀ᶠ k in atTop, Gaussian.inside x y ρ I J k / 10^16 <
      ∑ i ∈ Gaussian.window x y I J k ∩ (U k).simultaneous, ρ k i) := by
  intro x y ρ μ
  have hd := component_rows U P E d hp hw h₁ h₂ hf hg hω D G hc H.first.petersson H.hecke
  have h := lemma_16_1 U P E H F d hp (a := θ) (by norm_num [θ]) (by norm_num [θ])
    hw h₁ h₂ hf hg hω D G hc hG M
  let r : WindowData (n := fun k => (U k).F.d) x y ρ (localMass P G) :=
    ⟨fun k => uniform (U k).F,fun k i => mul_nonneg (hω k i).le (hG _),
      I,J,hi,hj,hz,h.plain.intervals⟩
  have e := window_of_components U P E H F d hp hw h₁ h₂ hf hg hω D G hc hG M hd I J hi hj hz
  have hs (A : Instance) (h : forbidden A P = P) : A.D.q.primeFactors ⊆ P := by
    rw [forbidden_eq] at h
    exact fun p hm => h ▸ mem_union_right P hm
  have hpure := pure_rows U P E H.first.petersson H.hecke d hp hw h₁ h₂
    (hs _ (hf 0)) (hs _ (hg 0)) hω D G hc
  have t := four_rows U P E H F d hp hw h₁ h₂ hf hg hω D G hc
  have hn := assemble U P hpure ⟨t.xu,t.xv,t.yu,t.yv,hd.lp,hd.rp,hd.ls,hd.rs⟩
  exact ⟨r.mass_pos,e.1,e.2.1,window_pair U P r M h hn,e.2.2⟩

end QuadraticTwists.Arithmetic.Joint.Intervals
