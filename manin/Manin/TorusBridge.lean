import Manin.TorusBoxExpansion
import Manin.TorusSmoothData

/-! Proposition 8.4. Pass from the two kinds of box limits to both
families of smoothed estimates on the open orbit. -/

namespace Manin

open MeasureTheory Filter Topology Set

variable {K N H L W V Z B E : Type*}
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [LocallyCompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [MeasurableSpace N]
    [CommGroup H] [TopologicalSpace H] [T2Space H] [CompactSpace H]
    [MeasurableSpace H] [MeasurableMul H]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [LocallyCompactSpace L]
    [MeasurableSpace L] [BorelSpace L] [BorelSpace (H × L)]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W] [Preorder W]
    [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    [Fintype E] {ν : Measure (K × N)} {a : K × N → H} {u : K × N → W} {q : K → H × L}
    {ξ : K × N → Z} {ω : Measure Z} [IsFiniteMeasure ω] {du : Measure W}
    {dt : Measure V} [SFinite dt] {l : Filter V}
    {σ : E → (H →ₜ* Circle)} {e : E → Z → ℂ} {ev : B → Z → ℂ}
    {sT iT β : ℕ} {ρT : ℝ} {s : Set K}

theorem torus_smooth_of_boxes
    (dk : Measure K) [IsFiniteMeasureOnCompacts dk] [Measure.IsOpenPosMeasure dk]
    (dc : Measure H) [IsFiniteMeasure dc] [dc.IsMulLeftInvariant]
    (dℓ : Measure L) [SFinite dℓ] [IsFiniteMeasureOnCompacts dℓ]
    (D : W ≃L[ℝ] V × L) (Γ : Subgroup K) [DiscreteTopology Γ] [Countable Γ]
    [MeasurableSMul Γ K] [SMulInvariantMeasure Γ K dk]
    (hΓ : IsClosed (Γ : Set K)) (hq : IsQuotientMap q)
    (hinv : ∀ (γ : Γ) g, q (γ • g) = q g)
    (hfib : ∀ g g', q g = q g' → ∃ γ : Γ, γ • g = g')
    (hrel : ∀ y : K × N, q y.1 = (a y,(D (u y)).2))
    (hfund : IsFundamentalDomain Γ s dk) (hπ : dc.prod dℓ = (dk.restrict s).map q)
    (hsep : ∀ x y : H, x ≠ y → ∃ χ : H →ₜ* Circle, χ x ≠ χ y)
    (hs : 0 < sT) (hm : dc.real univ = ρT * (iT : ℝ) / sT)
    (hj : du.map D = ENNReal.ofReal (iT : ℝ) • dt.prod dℓ)
    (hl : Tendsto (fun t => D.symm (t,0)) l atTop)
    (hb : VolumeBoxBound ν u) (hu : Measurable u) (ha : Measurable a)
    (hξ : Measurable ξ) (hσ : Function.Injective σ) (he : ∀ i, IsLocallyConstant (e i))
    (heval : ∀ i y, e i (ξ y) = (σ i (a y) : ℂ))
    (n₀ : N) (hι : Continuous (fun k => ξ (k,n₀))) (h1 : (q 1).1 = 1)
    (hbm : MeasurableSet (brauerSet ev))
    (hsum : ∀ z, (sT : ℂ) * (∑ i, e i z) =
      (brauerSet ev).indicator (fun _ => (β : ℂ)) z)
    (h0 : ∀ (f : C(Z,ℂ)) (k : W → ℂ), Continuous k → HasCompactSupport k →
      Tendsto (fun t => ∫ y, f (ξ y) * k (u y - t) ∂ν) atTop
        (𝓝 ((ρT : ℂ) * (∫ z, f z ∂ω) * ∫ w, k w ∂du)))
    (hz : ∀ χ : H →ₜ* Circle, χ ∉ range σ →
      ∀ (f : C(Z,ℂ)) (k : W → ℂ), Continuous k → HasCompactSupport k →
        Tendsto (fun t => ∫ y, f (ξ y) * (χ (a y) : ℂ) * k (u y - t) ∂ν) atTop (𝓝 0)) :
    TorusSmoothBound Γ dk ν (fun y => (D (u y)).1) ∧
      ∀ (φ : Z → ℂ) (ψ : V → ℂ), Continuous φ → Continuous ψ → HasCompactSupport ψ →
      TorusSmoothLimit Γ dk ν (fun y => (D (u y)).1) (φ ∘ ξ) ψ l
        ((β : ℂ) * (∫ z in brauerSet ev, φ z ∂ω) * ∫ v, ψ v ∂dt) := by
  refine ⟨torus_smooth_bound dk D Γ hΓ hq hinv hfib hrel hb hu ha,?_⟩
  intro φ ψ hφ hψ hk
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  have hchar (i : E) : Continuous (fun z : H × L => (σ i z.1 : ℂ)) :=
    continuous_subtype_val.comp ((map_continuous (σ i)).comp continuous_fst)
  have hv (i : E) (k : K) : e i (ξ (k,n₀)) = (σ i (q k).1 : ℂ) := by
    have hqk : (q k).1 = a (k,n₀) := congrArg Prod.fst (hrel (k,n₀))
    rw [hqk,heval]
  exact torus_smooth_limit dk D Γ hΓ hq hinv hfib hrel hb hu ha hfund hπ
    (σ := fun i z => (σ i z.1 : ℂ)) hchar he hι hv
    (fun i => by simp [h1]) hbm hsum hφ (hφ.measurable.comp hξ)
    (fun y => hM (ξ y) (mem_univ _)) hψ hk
    (torus_box_expansion dc dℓ D hsep hs hm hj hl hb hu ha hξ hσ
      (fun i => (he i).continuous) heval h0 hz hφ hψ hk)

end Manin
