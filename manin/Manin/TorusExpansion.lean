import Manin.TorusMode
import Manin.TorusApproximation
import Manin.TorusControl

/-! Proposition 8.4. The weighted integral on the full open orbit
converges to the finite Fourier expansion for every fixed compactly
supported test on the torus quotient in split coordinates. -/
namespace Manin

open MeasureTheory Filter Set Topology
open scoped ComplexConjugate Classical

variable {H E W V L Y : Type*} [CommGroup H] [TopologicalSpace H] [T2Space H] [CompactSpace H]
    [MeasurableSpace H] [MeasurableMul H] [Fintype E]
    (dc : Measure H) [IsFiniteMeasure dc] [dc.IsMulLeftInvariant]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W] [Preorder W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [MeasurableSpace L] [BorelSpace L]
    [LocallyCompactSpace L] [OpensMeasurableSpace (H × L)] [MeasurableSpace Y]
    (dℓ : Measure L) [SFinite dℓ] [IsFiniteMeasureOnCompacts dℓ]
    {iT sT : ℕ} {ρT : ℝ} {du : Measure W} {dt : Measure V} [SFinite dt]
    {ν : Measure Y} {u : Y → W} {a : Y → H} {φ : Y → ℂ} {B : ℝ}
    (D : W ≃L[ℝ] V × L) {l : Filter V}

theorem torus_expansion (σ : E → (H →ₜ* Circle)) (P : E → ℂ)
    (hsep : ∀ x y : H, x ≠ y → ∃ χ : H →ₜ* Circle, χ x ≠ χ y)
    (hs : 0 < sT) (hm : dc.real univ = ρT * (iT : ℝ) / sT)
    (hj : du.map D = ENNReal.ofReal (iT : ℝ) • dt.prod dℓ)
    (hl : Tendsto (fun t => D.symm (t,0)) l atTop)
    (hb : VolumeBoxBound ν u) (hu : Measurable u) (ha : Measurable a)
    (hφ : Measurable φ) (hB : ∀ y, ‖φ y‖ ≤ B)
    (hbox : ∀ (χ : H →ₜ* Circle) (k : W → ℂ), Continuous k → HasCompactSupport k →
      Tendsto (fun w => ∫ y, φ y * (χ (a y) : ℂ) * k (u y - w) ∂ν) atTop
        (𝓝 ((ρT : ℂ) * (∑ i, if χ = σ i then P i else 0) * ∫ w, k w ∂du)))
    {ψ : V → ℂ} (hψ : Continuous ψ) (hk : HasCompactSupport ψ)
    {Φ : H × L → ℂ} (hΦ : Continuous Φ) (hc : HasCompactSupport Φ) :
    Tendsto (fun t => ∫ y, Φ (a y,(D (u y)).2) * φ y * ψ ((D (u y)).1 - t) ∂ν) l
      (𝓝 ((sT : ℂ) * (∑ i, (∫ z : H × L, Φ z * conj (σ i z.1 : ℂ) ∂dc.prod dℓ) *
        P i) * ∫ v, ψ v ∂dt)) := by
  let A : Y → H × L := fun y => (a y,(D (u y)).2)
  let w : V → Y → ℂ := fun t y => φ y * ψ ((D (u y)).1 - t)
  have hA : Measurable A := ha.prodMk (D.continuous.snd.measurable.comp hu)
  have hw (t : V) : Measurable (w t) :=
    hφ.mul ((hψ.comp (D.continuous.fst.sub continuous_const)).measurable.comp hu)
  have hcontrol (b : L → ℝ) (h : Continuous b) (h' : HasCompactSupport b) :=
    torus_control D hb hu hφ hB h h' hψ hk
  have hmodes (χ : H →ₜ* Circle) (g : L → ℂ) (hg : Continuous g) (hgc : HasCompactSupport g) :
      Tendsto (fun t => ∫ y, ((χ (A y).1 : ℂ) * g (A y).2) * w t y ∂ν) l
        (𝓝 ((sT : ℂ) * (∑ i, (∫ z : H × L, (χ z.1 : ℂ) * g z.2 *
          conj (σ i z.1 : ℂ) ∂dc.prod dℓ) * P i) * ∫ v, ψ v ∂dt)) := by
    simpa only [A,w,mul_assoc] using
      torus_mode_limit dc dℓ D χ σ P hs hm hj hl (hbox χ) hψ hk hg hgc
  simpa only [A,w,mul_assoc] using torus_approximation dc dℓ σ P (∫ v, ψ v ∂dt)
    sT hsep hA hw hcontrol hmodes hΦ hc

end Manin
