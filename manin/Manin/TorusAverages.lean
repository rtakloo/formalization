import Manin.TorusWeighted

/-! Proposition 8.4. Choose the bump inside both a prescribed neighborhood
and the range where the local metric identities apply. Transport either
a bound or a limit of integrals with that single bump. -/

namespace Manin

open MeasureTheory Filter Topology Set

variable {K N E V : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K] [MeasurableMul₂ K] [WeaklyLocallyCompactSpace K]
    [MeasurableSpace N] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem torus_average_transport (dk : Measure K) (dn : Measure N)
    [SFinite dk] [SFinite dn] [dk.IsMulLeftInvariant]
    {Γ : Subgroup K} [Countable Γ] [DiscreteTopology Γ] [MeasurableSingletonClass Γ]
    (hΓ : IsClosed (Γ : Set K)) {ν : Measure (K × N)}
    {c : K → N → N} {j : K → ℝ} (hc : Measurable (Function.uncurry c))
    (hj : Measurable j) (hjn : ∀ k, 0 ≤ j k)
    (hmap : ∀ k, ENNReal.ofReal (j k) • dn.map (c k) = dn)
    {w : K × N → ℝ} (hw : Measurable w) (hwn : ∀ p, 0 ≤ w p)
    (hν : ν = (dk.prod dn).withDensity (fun p => ENNReal.ofReal (w p)))
    (g : V → K × N → E) (G : V → (Γ × N) × K → E) (P : (V → E) → Prop)
    (he : ∀ᶠ k in 𝓝 (1 : K), ∀ (t : V) (z : Γ × N),
      (j k * w ((z.1 : K) * k, c k z.2)) • g t ((z.1 : K) * k, c k z.2) = G t (z,k))
    (h : ∀ U ∈ 𝓝 (1 : K), ∃ f : K → ℝ, Continuous f ∧ HasCompactSupport f ∧
      (∀ k, 0 ≤ f k) ∧ tsupport f ⊆ U ∧ (∫ k, f k ∂dk) = 1 ∧
      (∀ t, Integrable (fun p => periodize Γ f p.1 • g t p) ν) ∧
        P (fun t => ∫ p, periodize Γ f p.1 • g t p ∂ν))
    (U : Set K) (hU : U ∈ 𝓝 (1 : K)) :
    let μ := (Measure.count : Measure Γ).prod dn
    ∃ κ : Measure K, IsProbabilityMeasure κ ∧ (∀ᵐ k ∂κ, k ∈ U) ∧
      (∀ t, Integrable (G t) (μ.prod κ)) ∧ P (fun t => ∫ p, G t p ∂μ.prod κ) := by
  let μ := (Measure.count : Measure Γ).prod dn
  obtain ⟨f,hf,hk,hn,hs,hm,hi,hP⟩ := h _ (inter_mem hU he)
  let κ := bumpMeasure dk f
  have hκ : IsProbabilityMeasure κ := isProbabilityMeasure_bumpMeasure hf hn hm
  have hsupp : ∀ᵐ k ∂κ, k ∈ tsupport f := ae_mem_tsupport_bumpMeasure hf
  have htest (t : V) : Integrable (G t) (μ.prod κ) ∧
      (∫ p, periodize Γ f p.1 • g t p ∂ν) = ∫ p, G t p ∂μ.prod κ := by
    obtain ⟨hit,het⟩ := torus_weighted_transfer dk dn hΓ hf hk hn hc hj hjn hmap
      hw hwn hν (g t) (hi t)
    have heq : (fun p : (Γ × N) × K =>
        (j p.2 * w ((p.1.1 : K) * p.2,c p.2 p.1.2)) •
          g t ((p.1.1 : K) * p.2,c p.2 p.1.2)) =ᵐ[μ.prod κ] G t := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hsupp] with p hp
      exact (hs hp).2 t p.1
    exact ⟨hit.congr heq,het.trans (integral_congr_ae heq)⟩
  refine ⟨κ,hκ,hsupp.mono (fun _ hk' => (hs hk').1),fun t => (htest t).1,?_⟩
  exact (congrArg P (funext fun t => (htest t).2)).mp hP

end Manin
