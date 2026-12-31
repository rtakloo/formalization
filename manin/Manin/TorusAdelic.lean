import Manin.TorusPartial

/-! Proposition 8.4. Derive the comparison functions on the compactification
from metric ratios for the full vector of boundary heights. -/

namespace Manin

open MeasureTheory Filter Topology

variable {K N V A W : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K] [MeasurableMul₂ K] [LocallyCompactSpace K]
    [MeasurableSpace N] [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    [MeasurableSpace V] [BorelSpace V] [TopologicalSpace A] [CompactSpace A]
    [MeasurableSpace A] [OpensMeasurableSpace A] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [MeasurableSpace W] [BorelSpace W] {Γ : Subgroup K} [Countable Γ] [DiscreteTopology Γ]
    [MeasurableSingletonClass Γ] {c : K → N → N} {j : K → ℝ} {ν : Measure (K × N)}
    {u : K × N → W} {ξ : K × N → A} {act : K × A → A}
    {φ : A → ℂ} {ψ : V → ℂ} {l : Filter V} {J : ℂ}

def TorusSmoothBound (Γ : Subgroup K) (dk : Measure K) (ν : Measure (K × N))
    (v : K × N → V) : Prop :=
  ∀ b : V → ℝ, Continuous b → HasCompactSupport b → (∀ w, 0 ≤ b w) →
    ∀ U ∈ 𝓝 (1 : K), ∃ f : K → ℝ, Continuous f ∧ HasCompactSupport f ∧
      (∀ k, 0 ≤ f k) ∧ tsupport f ⊆ U ∧ (∫ k, f k ∂dk) = 1 ∧
      (∀ t, Integrable (fun p => periodize Γ f p.1 • b (v p - t)) ν) ∧
      ∃ M : ℝ, ∀ t, (∫ p, periodize Γ f p.1 • b (v p - t) ∂ν) ≤ M

def TorusSmoothLimit (Γ : Subgroup K) (dk : Measure K) (ν : Measure (K × N))
    (v : K × N → V) (Φ : K × N → ℂ) (ψ : V → ℂ) (l : Filter V) (J : ℂ) : Prop :=
  ∀ U ∈ 𝓝 (1 : K), ∃ f : K → ℝ, Continuous f ∧ HasCompactSupport f ∧
    (∀ k, 0 ≤ f k) ∧ tsupport f ⊆ U ∧ (∫ k, f k ∂dk) = 1 ∧
    (∀ t, Integrable (fun p => periodize Γ f p.1 • (Φ p * ψ (v p - t))) ν) ∧
    Tendsto (fun t => ∫ p, periodize Γ f p.1 • (Φ p * ψ (v p - t)) ∂ν) l (𝓝 J)

theorem torus_adelic (dk : Measure K) (dn : Measure N)
    [SFinite dk] [SFinite dn] [dk.IsMulLeftInvariant] (hΓ : IsClosed (Γ : Set K))
    (hc : Measurable (Function.uncurry c)) (hc1 : ∀ n, c 1 n = n)
    (hj : Continuous j) (hjn : ∀ k, 0 ≤ j k) (hj1 : j 1 = 1)
    (hmap : ∀ k, ENNReal.ofReal (j k) • dn.map (c k) = dn)
    (pr : W →L[ℝ] V) (κ : W →L[ℝ] ℝ)
    (hν : ν = (dk.prod dn).withDensity (fun p => ENNReal.ofReal (Real.exp (-κ (u p)))))
    (hu : Measurable u) (hξ : Measurable ξ)
    (ha : Continuous act) (ha1 : ∀ y, act (1,y) = y)
    (hact : ∀ k p, ξ (torusPoint c k p) = act (k,ξ p))
    (hr : LocalMetricRatios (fun k p => u (torusPoint c k p)) (fun k p => ξ (torusPoint c k p)))
    (hφ : Continuous φ) (hψ : Continuous ψ) (hk : HasCompactSupport ψ)
    (hb : TorusSmoothBound Γ dk ν (pr ∘ u))
    (hl : TorusSmoothLimit Γ dk ν (pr ∘ u) (φ ∘ ξ) ψ l J) :
    TorusPartial Γ dn (torusOriginal (fun z => Real.exp (-κ (u (torusBase z))))
      ((pr ∘ u) ∘ torusBase) (ξ ∘ torusBase) φ ψ) l J := by
  obtain ⟨F,R,hF,hF1,hR,hR1,hn,he⟩ := torus_motion hr pr κ hj hjn hj1
  have hw : Measurable (fun p => Real.exp (-κ (u p))) :=
    Real.continuous_exp.measurable.comp (κ.continuous.measurable.comp hu).neg
  refine torus_partial dk dn hΓ hc hj.measurable hjn hmap hw (fun _ => (Real.exp_pos _).le)
    hν (pr.continuous.measurable.comp hu) hξ ha ha1 hact hF hF1 hR hR1 hn ?_ hφ hψ hk hb hl
  have h1 (p : K × N) : torusPoint c 1 p = p := by simp [torusPoint,hc1]
  simpa only [Function.comp_apply,h1] using he

end Manin
