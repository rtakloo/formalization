import QuadraticTwists.VaryProjectionCounting
import QuadraticTwists.SmallProductTests
import QuadraticTwists.SmallProductPolylog

/-! Theorem 20.3, joint windows for every fixed finite local test. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.VaryProjection.Trimmed
open Sieve Sieve.SmallProduct TraceError Projection Real Filter Topology Finset Gaussian Intervals
open VaryRows
open Transfer hiding c
open LogTilt MeasureTheory
open scoped Classical
attribute [local instance] satoTate_probability satoTate_openPos satoTate_noAtoms
variable (U : ℕ → Pair) (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (ho : OrderedAtOne) {C : ℝ} (hH : Exceptions.Ratio.Hadamard C)
    (hs : Siegel) (sw : SW) (he : EulerAtOne) {A : ℝ} (hA : 0 < A)
    (hw : Tendsto (fun k => K (first (U k))) atTop atTop)
    (D : Ramanujan) (M : MethodOfMoments)
    (hn₁ : CentralNonnegative (Joint.left U)) (hn₂ : CentralNonnegative (Joint.right U))
    (I J : Set ℝ) (hI : I.OrdConnected) (hJ : J.OrdConnected) (hoi : IsOpen I) (hoj : IsOpen J)

include E H F ho hH hs sw he hA hw M hn₁ hn₂ hI hJ hoi hoj

theorem moving_joint
    (h₁ : Tendsto (fun k => log ((U k).D₁.q:ℝ) / log (K (first (U k)))) atTop (𝓝 0))
    (h₂ : Tendsto (fun k => log ((U k).D₂.q:ℝ) / log (K (first (U k)))) atTop (𝓝 0))
    (hprod : ∀ᶠ k in atTop, ((Exceptions.pairChar (U k).D₁.χ (U k).D₂.χ).conductor:ℝ) ≤
      (log (K (first (U k))))^A)
    (hω : ∀ k i, 0 < weight (U k).F i)
    {L : ∀ k, Fin (U k).F.d → ℝ} {B : ℤ → ℝ}
    (heich : EichlerSelberg (fun k => (U k).F) B)
    (hsym : SymmetricSquare (fun k => (U k).F) L)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (G : Cube P → ℝ) (hc : Continuous G) (hG : ∀ z, 0 ≤ G z) :
    (localMass P G * (normalMass I * normalMass J) / 10^16 ≤
      liminf (fun k => (∑ i ∈ centralWindow (U k) I J,
        weight (U k).F i * G (coords P hp D (U k).F i)) / ∑ i, weight (U k).F i) atTop) ∧
    (∫ z, G z * cubeDensity P z ∂(Measure.pi fun _ : ↥P => satoTate)) *
        (normalMass I * normalMass J) / 10^16 ≤
      liminf (fun k => ∑ i ∈ centralWindow (U k) I J,
        (1 / ((U k).F.d:ℝ)) * G (coords P hp D (U k).F i)) atTop := by
  refine Trimmed.theorem_1_2 U E H F sw hA hw h₁ h₂ hprod ?_ D M hn₁ hn₂ I J hI hJ hoi hoj
    hω heich hsym P hp G hc hG
  intro Q hQ hsub
  exact mixed_tests U Q hQ (first (U 0)) hsub H F E ho hH hs sw he D hω hA
    (show 0 < θ by norm_num [θ]) (show θ < 1/3 by norm_num [θ]) hw h₁ h₂ hprod

theorem polylog_joint
    (h₁ : ∀ᶠ k in atTop, ((U k).D₁.q:ℝ) ≤ (log (K (first (U k))))^A)
    (h₂ : ∀ᶠ k in atTop, ((U k).D₂.q:ℝ) ≤ (log (K (first (U k))))^A)
    (hω : ∀ k i, 0 < weight (U k).F i)
    {L : ∀ k, Fin (U k).F.d → ℝ} {B : ℤ → ℝ}
    (heich : EichlerSelberg (fun k => (U k).F) B)
    (hsym : SymmetricSquare (fun k => (U k).F) L)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (G : Cube P → ℝ) (hc : Continuous G) (hG : ∀ z, 0 ≤ G z) :
    (localMass P G * (normalMass I * normalMass J) / 10^16 ≤
      liminf (fun k => (∑ i ∈ centralWindow (U k) I J,
        weight (U k).F i * G (coords P hp D (U k).F i)) / ∑ i, weight (U k).F i) atTop) ∧
    (∫ z, G z * cubeDensity P z ∂(Measure.pi fun _ : ↥P => satoTate)) *
        (normalMass I * normalMass J) / 10^16 ≤
      liminf (fun k => ∑ i ∈ centralWindow (U k) I J,
        (1 / ((U k).F.d:ℝ)) * G (coords P hp D (U k).F i)) atTop := by
  exact moving_joint U E H F ho hH hs sw he (show 0 < 2*A by positivity) hw D M hn₁ hn₂
    I J hI hJ hoi hoj (polylog_subpower hw (fun n => by exact_mod_cast (U n).D₁.positive) h₁)
    (polylog_subpower hw (fun n => by exact_mod_cast (U n).D₂.positive) h₂)
    (polylog_product U ∅ (by simp) h₁ h₂) hω heich hsym P hp G hc hG

end QuadraticTwists.Arithmetic.Joint.VaryProjection.Trimmed
