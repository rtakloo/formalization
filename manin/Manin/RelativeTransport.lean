import Manin.TorusPair
import Manin.NilVolume
import Manin.VolumeTransport

/-! Section 9. On the mixed group the split logarithm vanishes.
Transport the inverse-height density, the box estimate and the weak
limit using the same chart. -/
namespace Manin
open MeasureTheory Filter Topology

theorem relative_pairing {K N H W V L : Type*} [Group K] {Γ : Subgroup K}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    (D : W ≃L[ℝ] V × L) (κ : W →L[ℝ] ℝ) {u : K × N → W} {q : K → H × L}
    (hinv : ∀ (γ : Γ) g, q (γ • g) = q g)
    (hrel : ∀ y : K × N, (q y.1).2 = (D (u y)).2) (h1 : (q 1).2 = 0)
    (z : Γ × N) :
    (κ.comp (D.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ V L)))
      (D (u (torusBase z))).1 = κ (u (torusBase z)) := by
  have he := hinv z.1 1
  change q ((z.1 : K) * 1) = q 1 at he
  rw [mul_one] at he
  have hz : (D (u (torusBase z))).2 = 0 := by
    rw [← hrel]
    change (q (z.1 : K)).2 = 0
    rw [he,h1]
  change κ (D.symm ((D (u (torusBase z))).1,0)) = _
  rw [← hz]
  exact congrArg κ (D.symm_apply_apply _)

variable {P G V : Type*} [MeasurableSpace P] [MeasurableSpace G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    {κ : V →L[ℝ] ℝ} {v : G → V} {w : P → V} {μ ν : Measure P} {h : P → ℝ}
    (e : P ≃ᵐ G)

omit [MeasurableSpace V] [BorelSpace V] in
theorem relative_density
    (hν : ν = μ.withDensity (fun z => ENNReal.ofReal (h z)))
    (hm : Measurable (fun g => Real.exp (-κ (v g))))
    (he : ∀ z, h z = Real.exp (-κ (v (e z)))) :
    ν.map e = (μ.map e).withDensity (fun g => ENNReal.ofReal (Real.exp (-κ (v g)))) := by
  ext s hs
  rw [hν,Measure.map_apply e.measurable hs,withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs,setLIntegral_map hs hm.ennreal_ofReal e.measurable]
  simp_rw [he]

variable {X A : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [BorelSpace G] [TopologicalSpace A] [MeasurableSpace A]
    {Γ : Subgroup G} {D : CountingData Γ A V} {ξ : G → A}
    {p : G → X} {x : P → X} {y : P → A}

omit [BorelSpace V] in
theorem relative_group_integral (H : GroupHeight D κ v ξ)
    (hν : ν.map e = (μ.map e).withDensity (fun g => ENNReal.ofReal (Real.exp (-κ (v g)))))
    (hv : v ∘ e = w) (hx : p ∘ e = x) (hy : ξ ∘ e = y)
    (K : X → ℂ) (φ : A → ℂ) (ψ : V → ℂ) (t : V) :
    (∫ g, K (p g) * groupWeight κ v ξ φ ψ t g ∂μ.map e) =
    ∫ z, K (x z) * φ (y z) * ψ (w z - t) ∂ν := by
  rw [← nil_groupWeight_integral H hν (fun g => K (p g)) φ ψ t,
    integral_map_equiv,← hx,← hy,← hv]
  simp only [Function.comp_apply,mul_assoc]

end Manin
