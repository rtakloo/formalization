import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Proposition 8.4. Transfer a nonnegative test to counting measure
and the smoothing measure, with the inverse conjugation modulus. -/

namespace Manin

open MeasureTheory
open scoped ENNReal

theorem torus_conjugate {Γ K N : Type*} [MeasurableSpace Γ] [Countable Γ]
    [MeasurableSingletonClass Γ] [MeasurableSpace K] [MeasurableSpace N]
    (dn : Measure N) (dk : Measure K) [SFinite dn] [SFinite dk]
    {f : K → ℝ≥0∞} {c : K → N → N} {j : K → ℝ≥0∞} {g : Γ × K × N → ℝ≥0∞}
    (hf : Measurable f) (hc : Measurable (Function.uncurry c)) (hj : Measurable j)
    (hmap : ∀ k, j k • dn.map (c k) = dn) (hg : Measurable g) :
    (∫⁻ p, ∑' γ : Γ, f p.1 * g (γ, p.1, p.2) ∂dk.prod dn) =
      ∫⁻ p, j p.2 * g (p.1.1, p.2, c p.2 p.1.2)
        ∂((Measure.count : Measure Γ).prod dn).prod (dk.withDensity f) := by
  let H : (Γ × N) × K → ℝ≥0∞ := fun p => j p.2 * g (p.1.1, p.2, c p.2 p.1.2)
  have hH : Measurable H := by
    have hC : Measurable (fun p : (Γ × N) × K => c p.2 p.1.2) :=
      hc.comp (measurable_snd.prodMk measurable_fst.snd)
    exact (hj.comp measurable_snd).mul
      (hg.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk hC)))
  have hI : Measurable (fun k : K => ∫⁻ q, H (q, k) ∂(Measure.count : Measure Γ).prod dn) :=
    hH.lintegral_prod_left'
  have hL (γ : Γ) : Measurable (fun p : K × N => f p.1 * g (γ, p.1, p.2)) :=
    (hf.comp measurable_fst).mul (hg.comp (measurable_prodMk_left (x := γ)))
  rw [lintegral_prod _ (Measurable.ennreal_tsum hL).aemeasurable,
    lintegral_prod_symm H hH.aemeasurable, lintegral_withDensity_eq_lintegral_mul dk hf hI]
  refine lintegral_congr fun k => ?_
  have hR : Measurable (fun q : Γ × N => H (q, k)) := hH.comp measurable_prodMk_right
  have hterm (γ : Γ) : Measurable (fun n => f k * g (γ, k, n)) :=
    (hL γ).comp measurable_prodMk_left
  change (∫⁻ n, ∑' γ : Γ, f k * g (γ, k, n) ∂dn) =
    f k * ∫⁻ q, H (q, k) ∂(Measure.count : Measure Γ).prod dn
  rw [lintegral_tsum (fun γ => (hterm γ).aemeasurable),
    lintegral_prod _ hR.aemeasurable, lintegral_count, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun γ => ?_
  have hm : Measurable (fun n => g (γ, k, n)) :=
    hg.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hck : Measurable (c k) := hc.of_uncurry_left
  have hmc : Measurable (fun n => g (γ, k, c k n)) := hm.comp hck
  change (∫⁻ n, f k * g (γ, k, n) ∂dn) = f k * ∫⁻ n, j k * g (γ, k, c k n) ∂dn
  rw [lintegral_const_mul _ hm, lintegral_const_mul _ hmc]
  have hsub : (∫⁻ n, g (γ, k, n) ∂(j k • dn.map (c k))) = ∫⁻ n, g (γ, k, n) ∂dn := by
    rw [hmap k]
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hm hck] at hsub
  rw [hsub]

end Manin
