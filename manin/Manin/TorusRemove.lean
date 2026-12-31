import Manin.TorusOriginal

/-! Proposition 8.4. Remove probability averaging and pass to a sum
of absolutely convergent integrals over the unipotent variable. -/

namespace Manin

open MeasureTheory Filter Topology Set

variable {A V Z K : Type*} [TopologicalSpace A] [CompactSpace A]
    [MeasurableSpace Z] [TopologicalSpace K] [Monoid K] [MeasurableSpace K]
    [NormedAddCommGroup V] [ProperSpace V] [MeasurableSpace V] [BorelSpace V]
    {μ : Measure Z} [SFinite μ] {F : K × A → V} {R : K × A → ℝ}
    {act : K × A → A} {d : Z → ℝ} {v : Z → V} {x : Z → A}
    {φ : A → ℂ} {ψ : V → ℂ} {l : Filter V} {J : ℂ}

theorem torus_remove [MeasurableSpace A] [OpensMeasurableSpace A]
    (ha : Continuous act) (ha1 : ∀ y, act (1,y) = y)
    (hF : Continuous F) (hF1 : ∀ y, F (1,y) = 0)
    (hR : Continuous R) (hR1 : ∀ y, R (1,y) = 1) (hn : ∀ p, 0 ≤ R p)
    (hd : Measurable d) (hdn : ∀ z, 0 ≤ d z) (hv : Measurable v) (hx : Measurable x)
    (hφ : Continuous φ) (hψ : Continuous ψ) (hk : HasCompactSupport ψ)
    (hb : ∀ b : V → ℝ, Continuous b → HasCompactSupport b → (∀ w, 0 ≤ b w) →
      ∀ U ∈ 𝓝 (1 : K), ∃ (κ : Measure K) (M : ℝ), IsProbabilityMeasure κ ∧
        (∀ᵐ k ∂κ, k ∈ U) ∧ ∀ t, Integrable (torusMovingWeight d v x F R b t) (μ.prod κ) ∧
          (∫ p, torusMovingWeight d v x F R b t p ∂μ.prod κ) ≤ M)
    (hl : ∀ U ∈ 𝓝 (1 : K), ∃ κ : Measure K, IsProbabilityMeasure κ ∧
      (∀ᵐ k ∂κ, k ∈ U) ∧ (∀ t, Integrable (torusPerturbed d v x act F R φ ψ t) (μ.prod κ)) ∧
      Tendsto (fun t => ∫ p, torusPerturbed d v x act F R φ ψ t p ∂μ.prod κ) l (𝓝 J)) :
    (∃ C : ℝ, ∀ t, Integrable (torusOriginal d v x φ ψ t) μ ∧
      (∫ z, ‖torusOriginal d v x φ ψ t z‖ ∂μ) ≤ C) ∧
      Tendsto (fun t => ∫ z, torusOriginal d v x φ ψ t z ∂μ) l (𝓝 J) := by
  have hbound := torus_ball_bound hF hF1 hR hR1 hn hd hdn hv hb
  obtain ⟨C,hC⟩ := torus_original_bound hd hdn hv hx hφ hψ hk hbound
  obtain ⟨r,hr⟩ := torus_variation ha ha1 hF hF1 hR hR1 hφ hψ hk
  obtain ⟨M,hM⟩ := hbound r
  refine ⟨⟨C,hC⟩,torus_shrink (K := K) (fun t => (hC t).1) hM ?_⟩
  intro ε hε
  obtain ⟨κ,hκ,hu,hi,ht⟩ := hl _ (hr ε hε)
  refine ⟨κ,torusPerturbed d v x act F R φ ψ,hκ,hi,?_,ht⟩
  intro t
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hu] with p hp
  exact torus_variation_weight (k := p.2) hdn hp t p.1

variable {Γ N : Type*} [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
    [Countable Γ] [MeasurableSpace N] {dn : Measure N} [SFinite dn]

omit [MeasurableSpace V] [BorelSpace V] [ProperSpace V] [NormedAddCommGroup V] in
theorem torus_partial_sum {g : V → Γ × N → ℂ}
    (h : (∃ C : ℝ, ∀ t, Integrable (g t) ((Measure.count : Measure Γ).prod dn) ∧
      (∫ z, ‖g t z‖ ∂(Measure.count : Measure Γ).prod dn) ≤ C) ∧
      Tendsto (fun t => ∫ z, g t z ∂(Measure.count : Measure Γ).prod dn) l (𝓝 J)) :
    (∃ C : ℝ, ∀ t, (∀ γ, Integrable (fun n => g t (γ,n)) dn) ∧
      Summable (fun γ => ∫ n, ‖g t (γ,n)‖ ∂dn) ∧
      (∑' γ, ∫ n, ‖g t (γ,n)‖ ∂dn) ≤ C ∧
      Summable (fun γ => ∫ n, g t (γ,n) ∂dn) ∧ ‖∑' γ, ∫ n, g t (γ,n) ∂dn‖ ≤ C) ∧
    Tendsto (fun t => ∑' γ, ∫ n, g t (γ,n) ∂dn) l (𝓝 J) := by
  obtain ⟨⟨C,hC⟩,ht⟩ := h
  refine ⟨⟨C,fun t => ?_⟩,ht.congr' (Eventually.of_forall fun t => ?_)⟩
  · obtain ⟨hi,hh⟩ := hC t
    obtain ⟨hg,hs,he⟩ := torus_count_unfold hi
    obtain ⟨_,hs',he'⟩ := torus_count_unfold hi.norm
    refine ⟨hg,hs',he'.symm.le.trans hh,hs,?_⟩
    rw [← he]
    exact (norm_integral_le_integral_norm _).trans hh
  · exact (torus_count_unfold (hC t).1).2.2

end Manin
