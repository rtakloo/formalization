import Manin.BigRaySupport

/-! Proposition 11.1. Fubini for a continuous translated height test
against a possibly infinite measure. The box bound gives sigma finiteness
and integrability of the entire transverse integral. -/
namespace Manin
open MeasureTheory Set Filter

theorem big_sigmaFinite_of_boxes {Y V : Type*} [MeasurableSpace Y] [NormedAddCommGroup V]
    {ν : Measure Y} {u : Y → V} (hb : VolumeBoxBound ν u) : SigmaFinite ν := by
  let s := fun k : ℕ => u ⁻¹' Metric.closedBall 0 (k : ℝ)
  refine Measure.sigmaFinite_of_countable (countable_range s) ?_ ?_
  · rintro _ ⟨k,rfl⟩
    obtain ⟨M,hM,h⟩ := hb k
    exact (h 0).trans_lt hM.lt_top
  · refine eq_univ_of_forall fun y => ?_
    obtain ⟨k,hk⟩ := exists_nat_gt ‖u y‖
    exact mem_sUnion.mpr ⟨s k,mem_range_self k,by
      simpa only [s,mem_preimage,Metric.mem_closedBall,dist_zero_right] using hk.le⟩

variable {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (ℓ : Fin (n+1) → ℝ) (hℓ : ∀ j, 0 < ℓ j)
    (η : Measure (Fin n → ℝ)) [η.IsAddHaarMeasure]
    {ν : Measure Y} {u : Y → Fin (n+1) → ℝ} {r : Fin (n+1) → ℝ}
    {h : Y → ℝ} {φ : Y → ℂ} {q : ℝ → ℝ} {ρ : (Fin n → ℝ) → ℝ} {L : ℝ}

theorem big_ray_integrable (hu : Measurable u) (hr : ∀ y, r ≤ u y)
    (hb : VolumeBoxBound ν u) (hφ : Measurable φ) (hC : ∃ C : ℝ, ∀ y, ‖φ y‖ ≤ C)
    (hq : Continuous q) (hk : HasCompactSupport q) (hρ : Continuous ρ) (hc : HasCompactSupport ρ)
    (hL : 1 ≤ L) :
    Integrable (fun p : (Fin n → ℝ) × Y => φ p.2 * (rayTest (bigOrthantChart ℓ hℓ)
      q ρ (u p.2 - L • (bigOrthantChart ℓ hℓ).symm (p.1,1)) : ℂ)) (η.prod ν) := by
  letI := big_sigmaFinite_of_boxes hb
  let e := bigOrthantChart ℓ hℓ
  let H := fun p : (Fin n → ℝ) × Y =>
    φ p.2 * (rayTest e q ρ (u p.2 - L • e.symm (p.1,1)) : ℂ)
  have ht : Continuous (fun t : Fin n → ℝ => L • e.symm (t,1)) :=
    continuous_const.smul (e.symm.continuous.comp (continuous_id.prodMk continuous_const))
  have hm : Measurable H :=
    (hφ.comp measurable_snd).mul (Complex.continuous_ofReal.measurable.comp
      ((continuous_rayTest e hq hρ).measurable.comp
        ((hu.comp measurable_snd).sub (ht.measurable.comp measurable_fst))))
  obtain ⟨M,_,hM⟩ := big_ray_norm_integral e hb hu hφ hC hq hk hρ hc
  obtain ⟨R,hR⟩ := big_ray_zero ℓ hℓ hr hk hc
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun t => (hM L t).1,?_⟩
  let K := Metric.closedBall (0 : Fin n → ℝ) R
  have hK : Integrable (K.indicator (fun _ => M)) η :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const.mpr (Or.inr (isCompact_closedBall _ _).measure_lt_top))
  refine hK.mono' hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  by_cases hx : t ∈ K
  · rw [indicator_of_mem hx,Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (hM L t).2
  · have ht' : R < ‖t‖ := by
      simpa only [K,Metric.mem_closedBall,dist_zero_right,not_le] using hx
    rw [indicator_of_not_mem hx]
    simp [H,e,hR L hL t ht']

theorem big_ray_fubini (hu : Measurable u) (hr : ∀ y, r ≤ u y)
    (hh : ∀ y, h y = ∑ j, ℓ j * u y j)
    (hb : VolumeBoxBound ν u) (hφ : Measurable φ) (hC : ∃ C : ℝ, ∀ y, ‖φ y‖ ≤ C)
    (hq : Continuous q) (hk : HasCompactSupport q) (hρ : Continuous ρ) (hc : HasCompactSupport ρ)
    (hn : (∫ t, ρ t ∂η) = 1) (hL : 1 ≤ L) :
    Integrable (bigRayMean (bigOrthantChart ℓ hℓ) ν u φ q ρ L) η ∧
    (∫ t, bigRayMean (bigOrthantChart ℓ hℓ) ν u φ q ρ L t ∂η) =
      (∫ y, φ y * (q (h y - L) : ℂ) ∂ν) / ((L^n : ℝ) : ℂ) := by
  letI := big_sigmaFinite_of_boxes hb
  let e := bigOrthantChart ℓ hℓ
  let H := fun p : (Fin n → ℝ) × Y =>
    φ p.2 * (rayTest e q ρ (u p.2 - L • e.symm (p.1,1)) : ℂ)
  have hi : Integrable H (η.prod ν) := big_ray_integrable ℓ hℓ η hu hr hb hφ hC hq hk hρ hc hL
  refine ⟨hi.integral_prod_left,?_⟩
  refine (integral_prod H hi).symm.trans ((integral_prod_symm H hi).trans ?_)
  rw [← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have he : (e (u y)).2 = h y := (big_orthant_height ℓ hℓ _).trans (hh y).symm
  have hxy : (fun t => H (t,y)) = (fun t =>
      (φ y * (q (h y - L) : ℂ)) * (ρ ((e (u y)).1 - L • t) : ℂ)) := by
    funext t
    simp only [H,rayTest,map_sub,map_smul,e.apply_symm_apply,Prod.fst_sub,Prod.snd_sub,
      Prod.smul_fst,Prod.smul_snd,he,smul_eq_mul,mul_one,Complex.ofReal_mul]
    ring
  dsimp only
  rw [hxy,integral_const_mul,integral_complex_ofReal,
    integral_shifted_bump hn _ (zero_lt_one.trans_le hL),Module.finrank_pi,Fintype.card_fin,
    Complex.ofReal_inv,div_eq_mul_inv]

end Manin
