import QuadraticTwists.VaryProjectionCross
import QuadraticTwists.VaryProjectionCubic

/-! Lemma 14.1 for subpower conductors and polylogarithmic primitive product. -/

noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.VaryProjection
open Sieve Sieve.SmallProduct TraceError Projection Real Filter Topology Finset
open Transfer MeasureTheory
variable [dl : DetectorLength]

theorem detector_limits (R : ℕ → Pair) (E : PrimeEstimates)
    (H : Petersson.Inputs) (hh : SecondStart.Hecke) 
    (hw : Tendsto (fun k => K (left R k)) atTop atTop)
    (h₁ : Tendsto (fun k => log ((R k).D₁.q:ℝ) / log (K (left R k))) atTop (𝓝 0))
    (h₂ : Tendsto (fun k => log ((R k).D₂.q:ℝ) / log (K (left R k))) atTop (𝓝 0))
    (D : Ramanujan) (hω : ∀ k i, 0 < weight (R k).F i)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (sw : SW) {A : ℝ} (hA : 0 < A)
    (hq : ∀ᶠ k in atTop, ((analyticPair (R k) P hp).ψ.conductor:ℝ) ≤ (log (K (left R k)))^A) (G : Cube P → ℝ) (hc : Continuous G) :
    let M := ∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)
    let f := fun k i => G (coords P hp D (R k).F i)
    let u := LeftU R
    let v := RightU R
    Tendsto (fun k => mean (R k).F fun i => f k i * u k i) atTop (𝓝 0) ∧
    Tendsto (fun k => mean (R k).F fun i => f k i * v k i) atTop (𝓝 0) ∧
    Tendsto (fun k => mean (R k).F fun i => f k i * (u k i * u k i)) atTop (𝓝 (Projection.c*M)) ∧
    Tendsto (fun k => mean (R k).F fun i => f k i * (v k i * v k i)) atTop (𝓝 (Projection.c*M)) ∧
    Tendsto (fun k => mean (R k).F fun i => f k i * (u k i * v k i)) atTop (𝓝 0) := by
  intro M f u v
  have h := detector_products R P hp sw hA hw h₁ h₂ hq E H hh
  have hu := detected_square R P u h.uu
  have hv := detected_square R P v h.vv
  have ht := test_continuous (left R) H hw hω hh D P hp
  have hvu := ht u 0 (first_bounded (left R) u hω H hw hu)
    (fun s hs => by simpa only [ite_self] using detector_mean (left R) H hw s hs.1) G hc
  have hvv := ht v 0 (first_bounded (left R) v hω H hw hv)
    (fun s hs => by simpa only [ite_self] using detector_mean (right R) H hw s hs.1) G hc
  have hcr := ht _ 0 (product_bounded (left R) u v hω hu hv) h.uv G hc
  rw [zero_mul] at hvu hvv hcr
  exact ⟨hvu,hvv,ht _ Projection.c (product_bounded (left R) u u hω hu hu) h.uu G hc,
    ht _ Projection.c (product_bounded (left R) v v hω hv hv) h.vv G hc,hcr⟩

theorem correlation_limits (R : ℕ → Pair) (E : PrimeEstimates)
    (H : SquareTrace.External) (F : Active.Fourier) 
    (hw : Tendsto (fun k => K (left R k)) atTop atTop)
    (h₁ : Tendsto (fun k => log ((R k).D₁.q:ℝ) / log (K (left R k))) atTop (𝓝 0))
    (h₂ : Tendsto (fun k => log ((R k).D₂.q:ℝ) / log (K (left R k))) atTop (𝓝 0))
    (D : Ramanujan) (hω : ∀ k i, 0 < weight (R k).F i)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (sw : SW) {A : ℝ} (hA : 0 < A)
    (hq : ∀ᶠ k in atTop, ((analyticPair (R k) P hp).ψ.conductor:ℝ) ≤ (log (K (left R k)))^A) (G : Cube P → ℝ) (hc : Continuous G) :
    let M := ∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)
    let f := fun k i => G (coords P hp D (R k).F i)
    let x := LeftV R P
    let y := RightV R P
    let u := LeftU R
    let v := RightU R
    Tendsto (fun k => mean (R k).F fun i => f k i * (x k i * u k i)) atTop (𝓝 (Projection.c*M)) ∧
    Tendsto (fun k => mean (R k).F fun i => f k i * (x k i * v k i)) atTop (𝓝 0) ∧
    Tendsto (fun k => mean (R k).F fun i => f k i * (y k i * u k i)) atTop (𝓝 0) ∧
    Tendsto (fun k => mean (R k).F fun i => f k i * (y k i * v k i)) atTop (𝓝 (Projection.c*M)) := by
  intro M f x y u v
  have ha := detector_products R P hp sw hA hw h₁ h₂ hq E H.first.petersson H.hecke
  have hb := detector_correlations R P hp sw hA hw h₁ h₂ hq E H.first H.hecke
  have hu := detected_square R P u ha.uu
  have hv := detected_square R P v ha.vv
  have hx := v_bounded (left R) P E H F D hω hp hw
    (Eventually.of_forall fun k => (R k).admissible₁) h₁
  have hy := v_bounded (right R) P E H F D hω hp hw
    (Eventually.of_forall fun k => (R k).admissible₂) h₂
  have ht := test_continuous (left R) H.first.petersson hw hω H.hecke D P hp
  have h₃ := ht _ 0 (product_bounded (left R) x v hω hx hv) hb.xv G hc
  have h₄ := ht _ 0 (product_bounded (left R) y u hω hy hu) hb.yu G hc
  rw [zero_mul] at h₃ h₄
  exact ⟨ht _ Projection.c (product_bounded (left R) x u hω hx hu) hb.xu G hc,
    h₃,h₄,ht _ Projection.c (product_bounded (left R) y v hω hy hv) hb.yv G hc⟩

theorem lemma_14_1 (R : ℕ → Pair) (E : PrimeEstimates)
    (H : SquareTrace.External) (F : Active.Fourier) 
    (hw : Tendsto (fun k => K (left R k)) atTop atTop)
    (h₁ : Tendsto (fun k => log ((R k).D₁.q:ℝ) / log (K (left R k))) atTop (𝓝 0))
    (h₂ : Tendsto (fun k => log ((R k).D₂.q:ℝ) / log (K (left R k))) atTop (𝓝 0))
    (D : Ramanujan) (hω : ∀ k i, 0 < weight (R k).F i)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (sw : SW) {A : ℝ} (hA : 0 < A)
    (hq : ∀ᶠ k in atTop, ((analyticPair (R k) P hp).ψ.conductor:ℝ) ≤ (log (K (left R k)))^A) (G : Cube P → ℝ) (hc : Continuous G) :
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
    detector_limits R E H.first.petersson H.hecke hw h₁ h₂ D hω P hp sw hA hq G hc,
    correlation_limits R E H F hw h₁ h₂ D hω P hp sw hA hq G hc,
    cubic_normalized R E H.first.petersson H.hecke D hw hω h₁ h₂ P hp G hc⟩


end QuadraticTwists.Arithmetic.Joint.VaryProjection
