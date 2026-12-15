import QuadraticTwists.VaryProjectionCross
import QuadraticTwists.VaryProjectionHigh

/-! Transfer all detector estimates to fixed clipped laws. -/

noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.VaryProjection
open Sieve Sieve.SmallProduct TraceError Projection Real Filter Topology Finset
open Transfer
variable [dl : DetectorLength]

theorem project_harmonic (R : ℕ → Pair) (E : PrimeEstimates)
    (H : SquareTrace.External) (F : Active.Fourier)
    (T : Inputs (fun k => (R k).F)) (D : Ramanujan)
    (hw : Tendsto (fun k => K (left R k)) atTop atTop)
    (h₁ : Tendsto (fun k => log ((R k).D₁.q:ℝ) / log (K (left R k))) atTop (𝓝 0))
    (h₂ : Tendsto (fun k => log ((R k).D₂.q:ℝ) / log (K (left R k))) atTop (𝓝 0))
    {j : ℕ} (hj : 0 < j) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (sw : SW) {A : ℝ} (hA : 0 < A)
    (hq : ∀ᶠ k in atTop, ((analyticPair (R k) P hp).ψ.conductor:ℝ) ≤ (log (K (left R k)))^A)
    (hs : places j ⊆ P) :
    ProjectedEstimates R (fun k => tilted (R k).F j (T.pos k)) P := by
  have ha := detector_products R P hp sw hA hw h₁ h₂ hq E H.first.petersson H.hecke
  have hb := detector_correlations R P hp sw hA hw h₁ h₂ hq E H.first H.hecke
  have hl := powers (left R) P E H.first.petersson H.hecke D hw T.pos h₁
  have hr := powers (right R) P E H.first.petersson H.hecke D hw T.pos h₂
  have ht := test_limit (left R) H.first.petersson hw T H.hecke D hj P hp hs
  have hu := detected_square R P (LeftU R) ha.uu
  have hv := detected_square R P (RightU R) ha.vv
  have hx := v_bounded (left R) P E H F D T.pos hp hw
    (Eventually.of_forall fun k => (R k).admissible₁) h₁
  have hy := v_bounded (right R) P E H F D T.pos hp hw
    (Eventually.of_forall fun k => (R k).admissible₂) h₂
  have hc (Y Z : Pair.Stat R) (t : ℝ) (h : Tested R P Y Z t)
      (hY : BoundedRow (left R) (fun k i => (Y k i)^2))
      (hZ : BoundedRow (left R) (fun k i => (Z k i)^2)) :
      Cov R (fun k => tilted (R k).F j (T.pos k)) Y Z t :=
    ht _ t (product_bounded (left R) Y Z T.pos hY hZ) h
  refine ⟨?_,?_,hc _ _ _ ha.uu hu hu,hc _ _ _ ha.vv hv hv,hc _ _ _ ha.uv hu hv,
    hc _ _ _ hb.xu hx hu,hc _ _ _ hb.xv hx hv,hc _ _ _ hb.yu hy hu,hc _ _ _ hb.yv hy hv,?_⟩
  · refine ht (LeftU R) 0 (first_bounded _ _ T.pos H.first.petersson hw hu) ?_
    intro s h
    simpa only [ite_self] using detector_mean (left R) H.first.petersson hw s h.1
  · refine ht (RightU R) 0 (first_bounded _ _ T.pos H.first.petersson hw hv) ?_
    intro s h
    simpa only [ite_self] using detector_mean (right R) H.first.petersson hw s h.1
  · filter_upwards [detected_powers _ T H.hecke D hj P hs hl,
      detected_powers _ T H.hecke D hj P hs hr] with k hu hv
    exact ⟨hu.1,hv.1,hu.2,hv.2⟩


end QuadraticTwists.Arithmetic.Joint.VaryProjection
