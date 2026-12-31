import Manin.SliceDensity

/-! §6.1, Step 2 and Corollary 6.4. Pull the inverse-height density and
a nonnegative translated window through an unweighted product chart.
The chart need not be injective. -/

namespace Manin

open MeasureTheory

section Density

variable {D Z G W : Type*} [MeasurableSpace D] [MeasurableSpace Z] [MeasurableSpace G]
    [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
    {dg : Measure D} {m : Measure Z} {μ : Measure G} {d : Z × G → D}
    {H : D → ℝ} {u : D → W} {ψ : W → ℝ}
    (hd : Measurable d) (hmap : (m.prod μ).map d = dg)
    (hH : Measurable H) (hH₀ : ∀ g, 0 ≤ H g)
    (hu : Measurable u) (hψ : Continuous ψ) (hψ₀ : ∀ w, 0 ≤ ψ w)

include hd hmap hH hH₀ hu hψ

/-- The two successive densities give one product density on the chart. -/
theorem slice_window_map (t : W) :
    (dg.withDensity (fun g => ENNReal.ofReal (H g))).withDensity
      (fun g => ENNReal.ofReal (ψ (u g - t))) =
    Measure.map d ((m.prod μ).withDensity
      (fun p => ENNReal.ofReal (H (d p) * ψ (u (d p) - t)))) := by
  have hp : Measurable (fun g => ψ (u g - t)) :=
    hψ.measurable.comp ((continuous_id.sub continuous_const).measurable.comp hu)
  rw [← withDensity_mul dg hH.ennreal_ofReal hp.ennreal_ofReal]
  ext s hs
  rw [withDensity_apply _ hs, ← hmap]
  simp only [Pi.mul_apply]
  rw [setLIntegral_map hs (hH.ennreal_ofReal.mul hp.ennreal_ofReal) hd,
    Measure.map_apply hd hs, withDensity_apply _ (hd hs)]
  simp only [ENNReal.ofReal_mul (hH₀ _)]

include hψ₀ in
/-- Integrability and the first integral identity in SliceSplit. -/
theorem slice_window_integral (t : W) (F : D → ℂ)
    (hi : Integrable F ((dg.withDensity (fun g => ENNReal.ofReal (H g))).withDensity
      (fun g => ENNReal.ofReal (ψ (u g - t))))) :
    Integrable (fun p => ((H (d p) * ψ (u (d p) - t) : ℝ) : ℂ) * F (d p)) (m.prod μ) ∧
    (∫ g, F g ∂(dg.withDensity (fun g => ENNReal.ofReal (H g))).withDensity
      (fun g => ENNReal.ofReal (ψ (u g - t)))) =
      ∫ p, ((H (d p) * ψ (u (d p) - t) : ℝ) : ℂ) * F (d p) ∂m.prod μ := by
  have hp : Measurable (fun g => ψ (u g - t)) :=
    hψ.measurable.comp ((continuous_id.sub continuous_const).measurable.comp hu)
  exact slice_density_integral hd ((hH.mul hp).comp hd)
    (fun p => mul_nonneg (hH₀ (d p)) (hψ₀ _))
    (slice_window_map hd hmap hH hH₀ hu hψ t) F hi

end Density

/-- Constancy of the two height data makes the weight independent of the
point in the chosen slice, simultaneously for every translate. -/
theorem slice_window_const {D Z G W : Type*} [Sub W] {d : Z × G → D} {U : Z → Set G}
    {H : D → ℝ} {u : D → W}
    (hH : ∀ z, ∀ g ∈ U z, ∀ k ∈ U z, H (d (z,g)) = H (d (z,k)))
    (hu : ∀ z, ∀ g ∈ U z, ∀ k ∈ U z, u (d (z,g)) = u (d (z,k)))
    (ψ : W → ℝ) (t : W) (z : Z) (g : G) (hg : g ∈ U z) (k : G) (hk : k ∈ U z) :
    ((H (d (z,g)) * ψ (u (d (z,g)) - t) : ℝ) : ℂ) =
      ((H (d (z,k)) * ψ (u (d (z,k)) - t) : ℝ) : ℂ) := by
  rw [hH z g hg k hk, hu z g hg k hk]

/-- Package the analytic splitting with the local geometric and operator
conditions. The only finite-mass requirements are on the slices U z. -/
theorem sliceSplit_of_window {D W ι E X : Type*} {Y : ι → Type*} {Z G : Type}
    [MeasurableSpace D] [MeasurableSpace Z] [MeasurableSpace G]
    [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
    {dg : Measure D} {m : Measure Z} {μ : Measure G} [SFinite m] [SFinite μ]
    {d : Z × G → D} {H : D → ℝ} {u : D → W} {ψ : W → ℝ} {U : Z → Set G}
    {x : D → X} {y : D → (∀ v, Y v)} {eval : E → X → ℂ}
    {A : ∀ v, Y v → E → E} {P : Finset ι → E → Prop} {v : ι}
    (hd : Measurable d) (hmap : (m.prod μ).map d = dg)
    (hH : Measurable H) (hH₀ : ∀ g, 0 ≤ H g)
    (hu : Measurable u) (hψ : Continuous ψ) (hψ₀ : ∀ w, 0 ≤ ψ w)
    (hm : ∀ z, MeasurableSet (U z)) (hf : ∀ z, μ (U z) ≠ ⊤)
    (hHc : ∀ z, ∀ g ∈ U z, ∀ k ∈ U z, H (d (z,g)) = H (d (z,k)))
    (huc : ∀ z, ∀ g ∈ U z, ∀ k ∈ U z, u (d (z,g)) = u (d (z,k)))
    (hy : ∀ z g k j, j ≠ v → y (d (z,g)) j = y (d (z,k)) j)
    (ha : ∀ S : Finset ι, v ∉ S → ∀ e, P S e → ∀ z g,
      (g ∉ U z → A v (y (d (z,g)) v) e = e) ∧
      (g ∈ U z → eval (A v (y (d (z,g)) v) e) (x (d (z,g))) =
        (μ.real (U z))⁻¹ • ∫ k in U z, eval e (x (d (z,k))) ∂μ)) (t : W) :
    SliceSplit ((dg.withDensity (fun g => ENNReal.ofReal (H g))).withDensity
      (fun g => ENNReal.ofReal (ψ (u g - t)))) x y eval A P v :=
  ⟨Z, G, inferInstance, inferInstance, m, μ, fun z g => d (z,g),
    fun z g => ((H (d (z,g)) * ψ (u (d (z,g)) - t) : ℝ) : ℂ), U,
    inferInstance, inferInstance, slice_window_integral hd hmap hH hH₀ hu hψ hψ₀ t,
    hm, hf, slice_window_const hHc huc ψ t, hy, ha⟩

end Manin
