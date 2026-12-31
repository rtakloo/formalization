import Manin.RelativeTransport
import Manin.RelativeUniform

/-! Section 9. Unfold the measure on the mixed group and obtain both
the box estimate and the translated limit at the identity. The same
quotient projection is used in the chart and in the periodization. -/
namespace Manin
open MeasureTheory Filter Topology
open scoped NNReal

variable {P G X A V : Type*} [MeasurableSpace P] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableMul G]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V] [MeasurableSpace V] [BorelSpace V]
    {Γ : Subgroup G} [Countable Γ] [DiscreteTopology Γ] [MeasurableSMul Γ G]
    {D : CountingData Γ A V} {κ : V →L[ℝ] ℝ} {v : G → V} {ξ : G → A}
    {dw : Measure V} {l : Filter V} {act : G × A → A} {p : G → X} {s : Set G}
    {π : Measure X} [IsProbabilityMeasure π] [π.IsOpenPosMeasure]
    {μ ν : Measure P} {h : P → ℝ} {x : P → X} {y : P → A} {w : P → V}
    (e : P ≃ᵐ G) [(μ.map e).IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts (μ.map e)] [(μ.map e).IsOpenPosMeasure]
    [SMulInvariantMeasure Γ G (μ.map e)]

theorem relative_counting (H : GroupHeight D κ v ξ)
    (hν : ν = μ.withDensity (fun z => ENNReal.ofReal (h z)))
    (hh : ∀ z, h z = Real.exp (-κ (v (e z))))
    (hv : v ∘ e = w) (hx : p ∘ e = x) (hy : ξ ∘ e = y)
    (hΓ : IsClosed (Γ : Set G)) (hp : IsOpenMap p) (hc : Continuous p)
    (hs : Function.Surjective p) (hinv : ∀ (γ : Γ) g, p (γ • g) = p g)
    (hfiber : ∀ g g', p g = p g' → ∃ γ : Γ, γ • g = g')
    (hd : IsFundamentalDomain Γ s (μ.map e)) (hπ : π = ((μ.map e).restrict s).map p)
    (ha : Continuous act) (h1 : ∀ z, act (1,z) = z)
    (he : ∀ g k, ξ (g*k) = act (k, ξ g))
    (hb : VolumeBoxBound ν w)
    (hw : ∀ (K : C(X,ℂ)) (φ : A → ℂ) (ψ : V → ℂ), Continuous φ → Continuous ψ →
      HasCompactSupport ψ →
      Tendsto (fun t => ∫ z, K (x z) * φ (y z) * ψ (w z - t) ∂ν) l
        (𝓝 ((D.beta : ℂ) * (∫ z, K z ∂π) * (∫ z, ψ z ∂dw) * ∫ z, φ z ∂D.omega))) :
    (∀ r : ℝ, BoxMass D (fun t => Metric.closedBall t r)) ∧
      TranslatedAlong D dw l id := by
  have hc' := continuous_groupHeight H
  have hm : Measurable (fun g => Real.exp (-κ (v g))) :=
    (Real.continuous_exp.comp (κ.continuous.comp hc').neg).measurable
  have hdens := relative_density e hν hm hh
  have hb' := volumeBoxBound_transport e.measurable
    (show ν.map e = (1 : ℝ≥0) • ν.map e from (one_smul _ _).symm) hc'.measurable hv hb
  have hbox := nil_box_of_volume H hdens hΓ hb'
  refine ⟨hbox,translatedAlong_of_relative_weak H hbox hΓ hp hc hs hinv hfiber hd hπ
    ha h1 he ?_ tendsto_id⟩
  intro φ ψ hφ hψ hk K
  exact (hw K φ ψ hφ hψ hk).congr' (Eventually.of_forall fun t =>
    (relative_group_integral e H hdens hv hx hy K φ ψ t).symm)

end Manin
