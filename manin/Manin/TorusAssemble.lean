import Manin.TorusBridge

/-! Proposition 8.4. Combine the box limits, evaluation diagram, quotient
normalization and local metric comparison on the open orbit. -/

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
    [Fintype E] [Fintype B] [AddCommGroup E] [AddCommGroup B] {ν : Measure (K × N)} {a : K × N → H} {u : K × N → W} {q : K → H × L}
    {ξ : K × N → Z} {ω : Measure Z} [IsFiniteMeasure ω] {du : Measure W}
    {dt : Measure V} [SFinite dt] {l : Filter V}
    {σ : E → (H →ₜ* Circle)} {ev : B → Z → ℂ}
    {sT iT β : ℕ} {ρT : ℝ} {s : Set K}

variable [MeasurableMul₂ K] [ProperSpace V] {j : K → ℝ} {c : K → N → N}
    {act : K × Z → Z} {p : B →+ E}

theorem torus_partial_of_boxes
    (dk : Measure K) [IsFiniteMeasureOnCompacts dk] [Measure.IsOpenPosMeasure dk]
    (dc : Measure H) [IsFiniteMeasure dc] [dc.IsMulLeftInvariant]
    (dℓ : Measure L) [SFinite dℓ] [IsFiniteMeasureOnCompacts dℓ]
    (D : W ≃L[ℝ] V × L) (Γ : Subgroup K) [DiscreteTopology Γ] [Countable Γ]
    [MeasurableSMul Γ K] [SMulInvariantMeasure Γ K dk]
    [MeasurableSingletonClass Γ] [dk.IsMulLeftInvariant] [SFinite dk]
    (dn : Measure N) [SFinite dn]
    (hc : Measurable (Function.uncurry c)) (hc1 : ∀ n, c 1 n = n)
    (hjc : Continuous j) (hjn : ∀ k, 0 ≤ j k) (hj1 : j 1 = 1)
    (hmap : ∀ k, ENNReal.ofReal (j k) • dn.map (c k) = dn)
    (κ : W →L[ℝ] ℝ)
    (hν : ν = (dk.prod dn).withDensity (fun y => ENNReal.ofReal (Real.exp (-κ (u y)))))
    (hact : Continuous act) (ha1 : ∀ y, act (1,y) = y)
    (heq : ∀ k y, ξ (torusPoint c k y) = act (k,ξ y))
    (hr : LocalMetricRatios (fun k y => u (torusPoint c k y)) (fun k y => ξ (torusPoint c k y)))
    (hΓ : IsClosed (Γ : Set K)) (hq : IsQuotientMap q)
    (hinv : ∀ (γ : Γ) g, q (γ • g) = q g)
    (hfib : ∀ g g', q g = q g' → ∃ γ : Γ, γ • g = g')
    (hrel : ∀ y : K × N, q y.1 = (a y,(D (u y)).2))
    (hfund : IsFundamentalDomain Γ s dk) (hπ : dc.prod dℓ = (dk.restrict s).map q)
    (hsep : ∀ x y : H, x ≠ y → ∃ χ : H →ₜ* Circle, χ x ≠ χ y)
    (hm : dc.real univ = ρT * (iT : ℝ) / sT)
    (hj : du.map D = ENNReal.ofReal (iT : ℝ) • dt.prod dℓ)
    (hl : Tendsto (fun t => D.symm (t,0)) l atTop)
    (hb : VolumeBoxBound ν u) (hu : Measurable u) (ha : Measurable a)
    (hξ : Measurable ξ) (hσ : Function.Injective σ)
    (hp : Function.Surjective p) (hd : DenseRange ξ) (hev : ∀ b, IsLocallyConstant (ev b))
    (heval : ∀ b y, ev b (ξ y) = (σ (p b) (a y) : ℂ))
    (he₀ : ∀ z, ev 0 z = 1) (hadd : ∀ b b' z, ev (b + b') z = ev b z * ev b' z)
    (hcard : Nat.card p.ker = sT) (hβ : Fintype.card B = β)
    (n₀ : N) (hι : Continuous (fun k => ξ (k,n₀))) (h1 : (q 1).1 = 1)
    (h0 : ∀ (f : C(Z,ℂ)) (k : W → ℂ), Continuous k → HasCompactSupport k →
      Tendsto (fun t => ∫ y, f (ξ y) * k (u y - t) ∂ν) atTop
        (𝓝 ((ρT : ℂ) * (∫ z, f z ∂ω) * ∫ w, k w ∂du)))
    (hz : ∀ χ : H →ₜ* Circle, χ ∉ range σ →
      ∀ (f : C(Z,ℂ)) (k : W → ℂ), Continuous k → HasCompactSupport k →
        Tendsto (fun t => ∫ y, f (ξ y) * (χ (a y) : ℂ) * k (u y - t) ∂ν) atTop (𝓝 0)) :
    ∀ (φ : Z → ℂ) (ψ : V → ℂ), Continuous φ → Continuous ψ → HasCompactSupport ψ →
      TorusPartial Γ dn (torusOriginal (fun z => Real.exp (-κ (u (torusBase z))))
        (fun z => (D (u (torusBase z))).1) (ξ ∘ torusBase) φ ψ)
        l ((β : ℂ) * (∫ z in brauerSet ev, φ z ∂ω) * ∫ v, ψ v ∂dt) := by
  have hs : 0 < sT := by
    rw [← hcard]
    exact Nat.card_pos
  have hbm : MeasurableSet (brauerSet ev) :=
    (isClopen_brauerSet he₀ hadd (fun b => (hev b).continuous)).isClosed.measurableSet
  obtain ⟨e,he,he',hsum⟩ := torus_brauer_sum (val := fun i y => (σ i (a y) : ℂ))
    hp hd hev heval he₀ hadd hcard hβ
  obtain ⟨hb',hl'⟩ := torus_smooth_of_boxes dk dc dℓ D Γ hΓ hq hinv hfib hrel hfund hπ
    hsep hs hm hj hl hb hu ha hξ hσ he he' n₀ hι h1 hbm hsum h0 hz
  intro φ ψ hφ hψ hk
  let pr := (ContinuousLinearMap.fst ℝ V L).comp D.toContinuousLinearMap
  exact torus_adelic dk dn hΓ hc hc1 hjc hjn hj1 hmap pr κ hν hu hξ
    hact ha1 heq hr hφ hψ hk hb' (hl' φ ψ hφ hψ hk)

end Manin
