import Manin.TorusBox
import Manin.TorusWindow
import Manin.TorusOrthogonal
import Mathlib.Tactic.Ring

/-! Proposition 8.4. Apply the box limit in one character mode and
convert its coefficient into the Fourier integral against dc dℓ. -/
namespace Manin
open MeasureTheory Filter Topology Set
open scoped ComplexConjugate Classical

variable {H E W V L Y : Type*} [CommGroup H] [TopologicalSpace H] [MeasurableSpace H]
    [MeasurableMul H] [Fintype E] (dc : Measure H) [IsFiniteMeasure dc]
    [dc.IsMulLeftInvariant] [MeasurableSpace L] (dℓ : Measure L) [SFinite dℓ]
    {iT sT : ℕ} {ρT : ℝ}

omit [CommGroup H] [TopologicalSpace H] [MeasurableMul H] [IsFiniteMeasure dc] [dc.IsMulLeftInvariant] in
theorem torus_mass_coefficient (hs : 0 < sT)
    (hm : dc.real univ = ρT * (iT : ℝ) / sT) :
    (sT : ℂ) * (dc.real univ : ℂ) = (ρT : ℂ) * iT := by
  have h : (sT : ℝ) * dc.real univ = ρT * (iT : ℝ) := by
    rw [hm,mul_comm,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hs.ne')]
  exact_mod_cast h

theorem torus_mode_coefficient (χ : H →ₜ* Circle) (σ : E → (H →ₜ* Circle))
    (hs : 0 < sT) (hm : dc.real univ = ρT * (iT : ℝ) / sT)
    (g : L → ℂ) (P : E → ℂ) (B : ℂ) :
    (ρT : ℂ) * (∑ i, if χ = σ i then P i else 0) * ((iT : ℂ) * B * ∫ l, g l ∂dℓ) =
      (sT : ℂ) * (∑ i, (∫ z : H × L, (χ z.1 : ℂ) * g z.2 * conj (σ i z.1 : ℂ)
        ∂dc.prod dℓ) * P i) * B := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [torus_orthogonal_integral dc χ (σ i) dℓ g]
  split
  · rw [← mul_assoc (sT : ℂ),← mul_assoc (sT : ℂ),
      torus_mass_coefficient dc hs hm]
    ring
  · simp

variable [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W]
    [Preorder W] [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [BorelSpace L] [MeasurableSpace Y]
    {du : Measure W} {dt : Measure V} [SFinite dt]
    {ν : Measure Y} {u : Y → W} {a : Y → H} {φ : Y → ℂ}
    (D : W ≃L[ℝ] V × L) {l : Filter V}

theorem torus_mode_limit (χ : H →ₜ* Circle) (σ : E → (H →ₜ* Circle)) (P : E → ℂ)
    (hs : 0 < sT) (hm : dc.real univ = ρT * (iT : ℝ) / sT)
    (hj : du.map D = ENNReal.ofReal (iT : ℝ) • dt.prod dℓ)
    (hl : Tendsto (fun t => D.symm (t,0)) l atTop)
    (hbox : ∀ k : W → ℂ, Continuous k → HasCompactSupport k →
      Tendsto (fun w => ∫ y, φ y * (χ (a y) : ℂ) * k (u y - w) ∂ν) atTop
        (𝓝 ((ρT : ℂ) * (∑ i, if χ = σ i then P i else 0) * ∫ w, k w ∂du)))
    {ψ : V → ℂ} {g : L → ℂ} (hψ : Continuous ψ) (hk : HasCompactSupport ψ)
    (hg : Continuous g) (hc : HasCompactSupport g) :
    Tendsto (fun t => ∫ y, ((χ (a y) : ℂ) * g (D (u y)).2) * φ y *
      ψ ((D (u y)).1 - t) ∂ν) l
      (𝓝 ((sT : ℂ) * (∑ i, (∫ z : H × L, (χ z.1 : ℂ) * g z.2 *
        conj (σ i z.1 : ℂ) ∂dc.prod dℓ) * P i) * ∫ v, ψ v ∂dt)) := by
  have H := (hbox _ (continuous_torusWindow D hψ hg) (compact_torusWindow D hk hc)).comp hl
  rw [integral_torusWindow D hj hψ hg, torus_mode_coefficient dc dℓ χ σ hs hm g P] at H
  refine H.congr' (Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply,torusWindow_translate]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by ring

end Manin
