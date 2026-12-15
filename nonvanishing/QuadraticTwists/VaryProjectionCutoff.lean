import QuadraticTwists.VaryProjectionRows
import QuadraticTwists.JointCutoff

/-! Conditional projection and numerical bound after the six Gaussian limits. -/

noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.VaryProjection.Trimmed
open Sieve Sieve.SmallProduct TraceError Projection Real Filter Topology Finset Gaussian Intervals
open ShortGaussian PrimeMoment VaryRows
open Transfer hiding c
variable (R : ℕ → Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (sw : SW) {A : ℝ} (hA : 0 < A)
    (hw : Tendsto (fun k => K (left R k)) atTop atTop)
    (h₁ : Tendsto (fun k => log ((R k).D₁.q:ℝ) / log (K (left R k))) atTop (𝓝 0))
    (h₂ : Tendsto (fun k => log ((R k).D₂.q:ℝ) / log (K (left R k))) atTop (𝓝 0))
    (hq : ∀ᶠ k in atTop, ((analyticPair (R k) P hp).ψ.conductor:ℝ) ≤ (log (K (left R k)))^A)
    (E : PrimeEstimates) (H : SquareTrace.External) (F : Active.Fourier)
    (hω : ∀ k t, 0 < weight (R k).F t) (D : Ramanujan)
    (G : Cube P → ℝ) (hc : Continuous G)
include sw hA hw h₁ h₂ hq E H F hω D hc

variable (hG : ∀ v, 0 ≤ G v) (M : MethodOfMoments)
include hG M
section
variable [dl : DetectorLength]

theorem lemma_16_2
    (h : SixLimits (z (Joint.left R) R P (fun k => (R k).D₁))
      (z (Joint.left R) R P (fun k => (R k).D₂))
      (density P hp D G (Joint.left R)) (LeftV R P) (RightV R P)
      (localMass P G) ((1+1/dl.a)*localMass P G))
    (I J : Set ℝ) (hi : I.OrdConnected) (hj : J.OrdConnected)
    (hz : 0 < localMass P G * (normalMass I * normalMass J)) :
    let x := z (Joint.left R) R P (fun k => (R k).D₁)
    let y := z (Joint.left R) R P (fun k => (R k).D₂)
    let ρ := density P hp D G (Joint.left R)
    let μ := restrictLaw (n := fun k => (R k).F.d) (fun k => uniform (R k).F)
      ρ (fun k i => mul_nonneg (hω k i).le (hG _)) (Gaussian.window x y I J)
    (∀ᶠ k in atTop, 0 < Gaussian.inside x y ρ I J k) ∧
    ProjectedEstimates R μ P ∧
    (∀ᶠ k in atTop, (μ k).moment 3 (Joint.row (R k) (μ k) P).t ≤ 10^3) := by
  intro x y ρ μ
  let r : WindowData (n := fun k => (R k).F.d) x y ρ (localMass P G) :=
    ⟨fun k => uniform (R k).F,fun k i => mul_nonneg (hω k i).le (hG _),
      I,J,hi,hj,hz,h.plain.intervals⟩
  have hn := detector_rows R P hp sw hA hw h₁ h₂ hq E H F hω D G hc
  have e := projection R P r M h hn
  exact ⟨r.mass_pos,e,(components R μ P e).mono fun _ hk => hk.cubic⟩


end

theorem joint_cutoff (h : SixLimits (z (Joint.left R) R P (fun k => (R k).D₁))
      (z (Joint.left R) R P (fun k => (R k).D₂))
      (density P hp D G (Joint.left R)) (LeftV R P) (RightV R P)
      (localMass P G) ((1+1/θ)*localMass P G))
    (I J : Set ℝ) (hi : I.OrdConnected) (hj : J.OrdConnected) :
    let x := z (Joint.left R) R P (fun k => (R k).D₁)
    let y := z (Joint.left R) R P (fun k => (R k).D₂)
    let ρ := density P hp D G (Joint.left R)
    ∃ L : ℝ, Tendsto (fun a => liminf (cutoffMass (Gaussian.window x y I J) ρ
        (LeftV R P) (RightV R P) a) atTop) (𝓝[>] 0) (𝓝 L) ∧
      localMass P G * (normalMass I * normalMass J) / 10^16 ≤ L := by
  intro x y ρ
  have hn : ∀ k i, 0 ≤ ρ k i := fun k i => mul_nonneg (hω k i).le (hG _)
  apply cutoff_limit (Gaussian.window x y I J) ρ (LeftV R P) (RightV R P) hn
    (h.plain.intervals I J hi hj)
  intro hz
  let r : WindowData (n := fun k => (R k).F.d) x y ρ (localMass P G) :=
    ⟨fun k => uniform (R k).F,hn,I,J,hi,hj,hz,h.plain.intervals⟩
  have t := detector_rows R P hp sw hA hw h₁ h₂ hq E H F hω D G hc
  obtain ⟨a,ha,he⟩ := (window_pair R P r M h t).positive_threshold
  refine ⟨a,ha,?_⟩
  filter_upwards [he,r.mass_pos] with k hk hp'
  change 0 < ∑ i ∈ Gaussian.window x y I J k, ρ k i at hp'
  change 1 / 10^16 < (restrictLaw (n := fun k => (R k).F.d)
    (fun k => uniform (R k).F) ρ hn (Gaussian.window x y I J) k).mass
      (univ.filter fun i => a ≤ min |LeftV R P k i| |RightV R P k i|) at hk
  rw [restrict_mass _ _ _ _ _ _ hp',lt_div_iff₀ hp'] at hk
  unfold cutoffMass
  exact lt_of_eq_of_lt (by ring) hk


end QuadraticTwists.Arithmetic.Joint.VaryProjection.Trimmed
