import Manin.TorusPair

/-! Proposition 8.4. The smoothed integral, its uniform majorant and
local metric variation give absolute convergence, uniform bounds and the
limit of the actual sum over the rational torus. -/

namespace Manin

open MeasureTheory Filter Topology Set

variable {K N V A : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K] [MeasurableMul₂ K] [LocallyCompactSpace K]
    [MeasurableSpace N] [NormedAddCommGroup V] [ProperSpace V]
    [MeasurableSpace V] [BorelSpace V] [TopologicalSpace A] [CompactSpace A]
    [MeasurableSpace A] [OpensMeasurableSpace A]
    {Γ : Subgroup K} [Countable Γ] [DiscreteTopology Γ] [MeasurableSingletonClass Γ]
    {c : K → N → N} {j : K → ℝ} {ν : Measure (K × N)}
    {w : K × N → ℝ} {u : K × N → V} {ξ : K × N → A} {act : K × A → A}
    {F : K × A → V} {R : K × A → ℝ} {φ : A → ℂ} {ψ : V → ℂ}
    {l : Filter V} {J : ℂ}

def TorusPartial (Γ : Subgroup K) (dn : Measure N) (g : V → Γ × N → ℂ)
    (l : Filter V) (J : ℂ) : Prop :=
  (∃ C : ℝ, ∀ t, (∀ γ, Integrable (fun n => g t (γ,n)) dn) ∧
      Summable (fun γ => ∫ n, ‖g t (γ,n)‖ ∂dn) ∧
      (∑' γ, ∫ n, ‖g t (γ,n)‖ ∂dn) ≤ C ∧
      Summable (fun γ => ∫ n, g t (γ,n) ∂dn) ∧ ‖∑' γ, ∫ n, g t (γ,n) ∂dn‖ ≤ C) ∧
    Tendsto (fun t => ∑' γ, ∫ n, g t (γ,n) ∂dn) l (𝓝 J)

theorem torus_partial (dk : Measure K) (dn : Measure N)
    [SFinite dk] [SFinite dn] [dk.IsMulLeftInvariant] (hΓ : IsClosed (Γ : Set K))
    (hc : Measurable (Function.uncurry c)) (hj : Measurable j) (hjn : ∀ k, 0 ≤ j k)
    (hmap : ∀ k, ENNReal.ofReal (j k) • dn.map (c k) = dn)
    (hw : Measurable w) (hwn : ∀ p, 0 ≤ w p)
    (hν : ν = (dk.prod dn).withDensity (fun p => ENNReal.ofReal (w p)))
    (hu : Measurable u) (hξ : Measurable ξ)
    (ha : Continuous act) (ha1 : ∀ y, act (1,y) = y)
    (hact : ∀ k p, ξ (torusPoint c k p) = act (k,ξ p))
    (hF : Continuous F) (hF1 : ∀ y, F (1,y) = 0)
    (hR : Continuous R) (hR1 : ∀ y, R (1,y) = 1) (hn : ∀ p, 0 ≤ R p)
    (he : ∀ᶠ k in 𝓝 (1 : K), ∀ p, u (torusPoint c k p) = u p + F (k,ξ p) ∧
      j k * w (torusPoint c k p) = w p * R (k,ξ p))
    (hφ : Continuous φ) (hψ : Continuous ψ) (hk : HasCompactSupport ψ)
    (hb : ∀ b : V → ℝ, Continuous b → HasCompactSupport b → (∀ w, 0 ≤ b w) →
      ∀ U ∈ 𝓝 (1 : K), ∃ f : K → ℝ, Continuous f ∧ HasCompactSupport f ∧
        (∀ k, 0 ≤ f k) ∧ tsupport f ⊆ U ∧ (∫ k, f k ∂dk) = 1 ∧
        (∀ t, Integrable (fun p => periodize Γ f p.1 • b (u p - t)) ν) ∧
        ∃ M : ℝ, ∀ t, (∫ p, periodize Γ f p.1 • b (u p - t) ∂ν) ≤ M)
    (hl : ∀ U ∈ 𝓝 (1 : K), ∃ f : K → ℝ, Continuous f ∧ HasCompactSupport f ∧
        (∀ k, 0 ≤ f k) ∧ tsupport f ⊆ U ∧ (∫ k, f k ∂dk) = 1 ∧
        (∀ t, Integrable (fun p => periodize Γ f p.1 • (φ (ξ p) * ψ (u p - t))) ν) ∧
        Tendsto (fun t => ∫ p, periodize Γ f p.1 • (φ (ξ p) * ψ (u p - t)) ∂ν) l (𝓝 J)) :
    TorusPartial Γ dn (torusOriginal (w ∘ torusBase) (u ∘ torusBase) (ξ ∘ torusBase) φ ψ) l J := by
  have hm : Measurable (torusBase : Γ × N → K × N) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  apply torus_partial_sum
  refine torus_remove ha ha1 hF hF1 hR hR1 hn (hw.comp hm) (fun z => hwn (torusBase z))
    (hu.comp hm) (hξ.comp hm) hφ hψ hk ?_ ?_
  · intro b hbc hbk hbn U hU
    obtain ⟨κ,hκ,hs,hi,M,hM⟩ := torus_average_transport dk dn hΓ hc hj hjn hmap hw hwn hν
      (fun t p => b (u p - t))
      (torusMovingWeight (w ∘ torusBase) (u ∘ torusBase) (ξ ∘ torusBase) F R b)
      (fun L => ∃ M : ℝ, ∀ t, L t ≤ M) (torus_pair_bound Γ he b) (hb b hbc hbk hbn) U hU
    exact ⟨κ,M,hκ,hs,fun t => ⟨hi t,hM t⟩⟩
  · exact torus_average_transport dk dn hΓ hc hj hjn hmap hw hwn hν
      (fun t p => φ (ξ p) * ψ (u p - t))
      (torusPerturbed (w ∘ torusBase) (u ∘ torusBase) (ξ ∘ torusBase) act F R φ ψ)
      (fun L => Tendsto L l (𝓝 J)) (torus_pair Γ he hact φ ψ) hl

end Manin
