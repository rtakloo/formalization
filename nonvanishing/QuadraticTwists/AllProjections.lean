import QuadraticTwists.CombinedDetector
import QuadraticTwists.ConditionalProjection

/-! # All four projection assertions for a common length and common detectors -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint
open Sieve TraceError Transfer Filter Topology MeasureTheory
variable [dl : DetectorLength]

theorem lemma_14_1 (R : ℕ → Pair) (E : PrimeEstimates)
    (H : SquareTrace.External) (F : Active.Fourier) (d : MixedInput.AdditiveDavenport)
    (hw : Tendsto (fun k => K (left R k)) atTop atTop)
    (h₁ : ∀ k, (R k).D₁ = (R 0).D₁) (h₂ : ∀ k, (R k).D₂ = (R 0).D₂)
    (D : Ramanujan) (hω : ∀ k i, 0 < weight (R k).F i)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (G : Cube P → ℝ) (hc : Continuous G) :
    let M := ∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)
    let f := fun k i => G (coords P hp D (R k).F i)
    let x := LeftV R P
    let y := RightV R P
    let u := LeftU R
    let v := RightU R
    1.025 < Projection.c ∧
    (Tendsto (fun k => mean (R k).F fun i => f k i * u k i) atTop (𝓝 0) ∧
    Tendsto (fun k => mean (R k).F fun i => f k i * v k i) atTop (𝓝 0) ∧
    Tendsto (fun k => mean (R k).F fun i => f k i * (u k i * u k i)) atTop (𝓝 (Projection.c*M)) ∧
    Tendsto (fun k => mean (R k).F fun i => f k i * (v k i * v k i)) atTop (𝓝 (Projection.c*M)) ∧
    Tendsto (fun k => mean (R k).F fun i => f k i * (u k i * v k i)) atTop (𝓝 0)) ∧
    (Tendsto (fun k => mean (R k).F fun i => f k i * (x k i * u k i)) atTop (𝓝 (Projection.c*M)) ∧
    Tendsto (fun k => mean (R k).F fun i => f k i * (x k i * v k i)) atTop (𝓝 0) ∧
    Tendsto (fun k => mean (R k).F fun i => f k i * (y k i * u k i)) atTop (𝓝 0) ∧
    Tendsto (fun k => mean (R k).F fun i => f k i * (y k i * v k i)) atTop (𝓝 (Projection.c*M))) ∧
    ((∀ z, 0 ≤ G z) → M = 1 → ∀ᶠ k in atTop, mean (R k).F (fun i =>
      f k i * |2 + u k i + v k i|^3) ≤ 10^3) := by
  intro M f x y u v
  exact ⟨Projection.c_bounds.1,
    detector_limits R E H.first.petersson H.hecke d hw h₁ h₂ D hω P hp G hc,
    correlation_limits R E H F d hw h₁ h₂ D hω P hp G hc,
    cubic_normalized R E H.first.petersson H.hecke D hw hω h₁ h₂ P hp G hc⟩

end QuadraticTwists.Arithmetic.Joint
