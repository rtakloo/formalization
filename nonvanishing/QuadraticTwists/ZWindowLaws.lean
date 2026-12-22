import QuadraticTwists.CountingWindows

/-! # Two probability laws for the joint windows of Theorem 1.2 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Intervals
open Finset Filter Topology Sieve TraceError ShortGaussian Gaussian Projection
open Transfer hiding c
open LogTilt MeasureTheory
open scoped Classical
attribute [local instance] satoTate_probability satoTate_openPos satoTate_noAtoms
variable (U : ℕ → Pair) (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (d : MixedInput.AdditiveDavenport)
    (hw : Tendsto (fun k => K (first (U k))) atTop atTop)
    (h₁ : ∀ k, (U k).D₁ = (U 0).D₁) (h₂ : ∀ k, (U k).D₂ = (U 0).D₂)
    (D : Ramanujan) (M : MethodOfMoments)
    (hn₁ : CentralNonnegative (Joint.left U)) (hn₂ : CentralNonnegative (Joint.right U))
    (I J : Set ℝ) (hI : I.OrdConnected) (hJ : J.OrdConnected) (hoi : IsOpen I) (hoj : IsOpen J)

include E H F d hw h₁ h₂ M hn₁ hn₂ hI hJ hoi hoj

/-- Both window laws with transfer deduced from the trace and norm formulas. -/
theorem windows_from_formulas (hω : ∀ k i, 0 < weight (U k).F i)
    {L : ∀ k, Fin (U k).F.d → ℝ} {A : ℤ → ℝ}
    (heich : EichlerSelberg (fun k => (U k).F) A)
    (hsym : SymmetricSquare (fun k => (U k).F) L)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    let x := fun k => coords P hp D (U k).F
    let s := fun k => centralWindow (U k) I J
    LocalResult satoTate P (fun _ => 1) x (fun k => weight (U k).F) s (rate I J) ∧
    LocalResult satoTate P (cubeDensity P) x (fun k _ => 1 / ((U k).F.d:ℝ)) s (rate I J) :=
  window_laws U E H F d hw h₁ h₂
    (from_formulas (Joint.left U) H.first.petersson hw hω heich hsym)
    D M hn₁ hn₂ I J hI hJ hoi hoj P hp

end QuadraticTwists.Arithmetic.Joint.Intervals
