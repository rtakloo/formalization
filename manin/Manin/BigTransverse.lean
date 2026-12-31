import Manin.BigFubini
import Manin.BigRay
import Manin.BigSimplex
import Manin.TransverseLimit

/-! Proposition 11.1. The translated compact-test limit in the orthant
gives the one-dimensional angular limit after integration over the slice.
The coefficient includes the quotient measure of the weighted simplex. -/
namespace Manin
open MeasureTheory Set Filter Topology

variable {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (ℓ : Fin (n+1) → ℝ) (hℓ : ∀ j, 0 < ℓ j)
    {ν : Measure Y} {u : Y → Fin (n+1) → ℝ} {r : Fin (n+1) → ℝ}
    {h : Y → ℝ} {φ : Y → ℂ} {q : ℝ → ℝ} {A : ℂ}

include hℓ in
theorem big_transverse (hu : Measurable u) (hr : ∀ y, r ≤ u y)
    (hh : ∀ y, h y = ∑ j, ℓ j * u y j)
    (hb : VolumeBoxBound ν u) (hφ : Measurable φ) (hC : ∃ C : ℝ, ∀ y, ‖φ y‖ ≤ C)
    (ht : ∀ ψ : (Fin (n+1) → ℝ) → ℂ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun z => ∫ y, φ y * ψ (u y - z) ∂ν) atTop (𝓝 (A * ∫ x, ψ x)))
    (hq : Continuous q) (hk : HasCompactSupport q) :
    Tendsto (fun L : ℝ => (∫ y, φ y * (q (h y - L) : ℂ) ∂ν) / ((L^n : ℝ) : ℂ))
      atTop (𝓝 (A * ((1 / ((n.factorial : ℝ) * ∏ j, ℓ j) : ℝ) : ℂ) * ((∫ z, q z) : ℂ))) := by
  let e := bigOrthantChart ℓ hℓ
  let η := ENNReal.ofReal (1 / ∏ j, ℓ j) • (volume : Measure (Fin n → ℝ))
  have hp : 0 < ∏ j, ℓ j := Finset.prod_pos fun j _ => hℓ j
  letI : η.IsAddHaarMeasure := Measure.IsAddHaarMeasure.smul volume
    (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hp)).ne' ENNReal.ofReal_ne_top
  obtain ⟨ρ,hρ,hc,_,hn⟩ := exists_transverse_bump η
  let S : Set (Fin n → ℝ) := {t | ∀ j, 0 ≤ e.symm (t,1) j}
  let σ := (η.restrict S).map (fun t => e.symm (t,1))
  have hσ : (∫ _z, (1 : ℂ) ∂σ) = ((1 / ((n.factorial : ℝ) * ∏ j, ℓ j) : ℝ) : ℂ) := by
    have hm : Measurable (fun t : Fin n → ℝ => e.symm (t,1)) :=
      (e.symm.continuous.comp (continuous_id.prodMk continuous_const)).measurable
    rw [integral_const,Complex.real_smul,mul_one]
    have he : σ.real univ = η.real S := by
      unfold σ
      rw [map_measureReal_apply hm MeasurableSet.univ,
        preimage_univ,measureReal_restrict_apply_univ]
    rw [he,big_simplex_mass]
  have hl := ht (fun z => (rayTest e q ρ z : ℂ))
    (Complex.continuous_ofReal.comp (continuous_rayTest e hq hρ))
    ((compact_rayTest e hk hc).comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero)
  rw [integral_complex_ofReal,integral_rayTest e (big_orthant_map ℓ hℓ) hq hρ hn] at hl
  have hae := big_ray_ae ℓ hℓ η (φ := φ) hr (compact_rayTest e hk hc) hl
  obtain ⟨R,hR⟩ := big_ray_support ℓ hℓ (ν := ν) (φ := φ) hr hk hc
  obtain ⟨M,_,hM⟩ := big_ray_bound e hb hu hφ hC hq hk hρ hc
  have hf {L : ℝ} (hL : 1 ≤ L) := big_ray_fubini ℓ hℓ η hu hr hh hb hφ hC hq hk hρ hc hn hL
  have hlim := tendsto_transverse_integral (ν := η) (σ := σ)
    (F := bigRayMean e ν u φ q ρ) (c := A * ((∫ z, q z) : ℂ)) (ψ := fun _ => 1)
    e (big_ray_closed ℓ hℓ).measurableSet rfl continuous_const
    (isCompact_closedBall (0 : Fin n → ℝ) R)
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ h => (hf h).1)
    (Eventually.of_forall fun L t _ => hM L t)
    ((eventually_ge_atTop (1 : ℝ)).mono fun L hL t ht' =>
      hR L hL t (by simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using ht'))
    (by simpa only [mul_one,integral_complex_ofReal] using hae)
  rw [hσ,mul_right_comm] at hlim
  exact hlim.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun _ hL => (hf hL).2)

end Manin
