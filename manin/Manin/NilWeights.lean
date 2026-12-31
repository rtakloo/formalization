import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Corollary 6.4. Termwise variation of the translated height test.
The enlarged box is fixed before the tolerance is chosen. -/

namespace Manin

open Filter Topology

/-- Expand the three differences using the unshifted weight in the
last two terms. No division by the weight is necessary. -/
theorem nil_weight_product_bound {w w' P Q δ : ℝ} {z z' b b' : ℂ}
    (hw : 0 ≤ w) (hz : ‖z‖ ≤ P) (hz' : ‖z'‖ ≤ P) (hb' : ‖b'‖ ≤ Q)
    (hdw : |w' - w| ≤ δ * w) (hdz : ‖z' - z‖ ≤ δ) (hdb : ‖b' - b‖ ≤ δ) :
    ‖(w' : ℂ) * z' * b' - (w : ℂ) * z * b‖ ≤
      δ * (P * Q + Q + P) * w := by
  have hP := (norm_nonneg _).trans hz
  have hQ := (norm_nonneg _).trans hb'
  have hδ := (norm_nonneg _).trans hdz
  have hd : ‖w' - w‖ ≤ δ * w := by rwa [Real.norm_eq_abs]
  rw [show (w' : ℂ) * z' * b' - (w : ℂ) * z * b =
    ((w' : ℂ) - w) * z' * b' + (w : ℂ) * (z' - z) * b' +
      (w : ℂ) * z * (b' - b) by ring]
  refine (norm_add_le _ _).trans ((add_le_add_right (norm_add_le _ _) _).trans ?_)
  simp only [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hw]
  calc
    _ ≤ δ * w * P * Q + w * δ * Q + w * P * δ := by gcongr
    _ = _ := by ring

variable {G W : Type*} [Monoid G] [TopologicalSpace G] [NormedAddCommGroup W]
    {w : G → ℝ} {φ : G → ℂ} {u : G → W} {ψ : W → ℂ}

/-- Uniform control of the weight, adelic function and height displacement
gives a single enlarged box for all translates and all tolerances. -/
theorem nil_weight_variation (hw : ∀ g, 0 ≤ w g)
    (hwvar : ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝 (1 : G), ∀ g, |w (g*h) - w g| ≤ ε * w g)
    (hφb : ∃ P : ℝ, ∀ g, ‖φ g‖ ≤ P)
    (hφvar : ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝 (1 : G), ∀ g, ‖φ (g*h) - φ g‖ ≤ ε)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝 (1 : G), ∀ g, ‖u (g*h) - u g‖ ≤ ε)
    (hψ : Continuous ψ) (hk : HasCompactSupport ψ) :
    ∃ r : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝 (1 : G), ∀ t g,
      ‖(w (g*h) : ℂ) * φ (g*h) * ψ (u (g*h) - t) -
        (w g : ℂ) * φ g * ψ (u g - t)‖ ≤
          ε * (if ‖u g - t‖ ≤ r then w g else 0) := by
  obtain ⟨M, hM⟩ := (show IsCompact (tsupport ψ) from hk).exists_bound_of_continuousOn
    continuous_id.continuousOn
  have hzero (v : W) (hv : M < ‖v‖) : ψ v = 0 := by
    by_contra hn
    exact (not_le.mpr hv) (hM v (subset_closure hn))
  obtain ⟨P, hP⟩ := hφb
  obtain ⟨Q, hQ⟩ := hk.exists_bound_of_continuous hψ
  have hP₀ := (norm_nonneg _).trans (hP 1)
  have hQ₀ := (norm_nonneg _).trans (hQ 0)
  let C := P * Q + Q + P
  have hC : 0 < C + 1 := add_pos_of_nonneg_of_pos
    (add_nonneg (add_nonneg (mul_nonneg hP₀ hQ₀) hQ₀) hP₀) zero_lt_one
  refine ⟨M + 1, fun ε hε => ?_⟩
  let δ := ε / (C + 1)
  have hδ : 0 < δ := div_pos hε hC
  have hδε : δ * C ≤ ε := (mul_le_mul_of_nonneg_left (lt_add_one C).le hδ.le).trans_eq
    (div_mul_cancel₀ _ hC.ne')
  obtain ⟨η, hη, hnear⟩ :=
    Metric.uniformContinuous_iff.mp (hk.uniformContinuous_of_continuous hψ) δ hδ
  filter_upwards [hwvar δ hδ, hφvar δ hδ, hu (η / 2) (half_pos hη), hu 1 zero_lt_one]
    with h hw' hφ' hu' hu₁ t g
  by_cases hv : ‖u g - t‖ ≤ M + 1
  · rw [if_pos hv]
    have hd : dist (u (g*h) - t) (u g - t) < η := by
      rw [dist_eq_norm, sub_sub_sub_cancel_right]
      exact (hu' g).trans_lt (half_lt_self hη)
    have hψ' : ‖ψ (u (g*h) - t) - ψ (u g - t)‖ ≤ δ := by
      rw [← dist_eq_norm]
      exact (hnear hd).le
    exact (nil_weight_product_bound (hw g) (hP g) (hP (g*h)) (hQ _) (hw' g) (hφ' g)
      hψ').trans (mul_le_mul_of_nonneg_right hδε (hw g))
  · have hh := norm_sub_norm_le (u g - t) (u (g*h) - t)
    rw [sub_sub_sub_cancel_right] at hh
    have hd : ‖u g - u (g*h)‖ ≤ 1 := by rw [norm_sub_rev]; exact hu₁ g
    have hz := hzero (u g - t) (by linarith)
    have hz' := hzero (u (g*h) - t) (by linarith only [hv, hh, hd])
    simp [hv, hz, hz']

end Manin
