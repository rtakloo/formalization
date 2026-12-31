import Manin.NilUnfold
import Manin.NilUniform
import Mathlib.Topology.ContinuousMap.Compact

/-! Corollary 6.4. Unfold a continuous periodization before applying
the compactness argument. -/
namespace Manin
open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

variable {Γ G X J : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ]
    [MulAction Γ G] [MeasurableSpace G] [MeasurableSMul Γ G]
    [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [OpensMeasurableSpace X] {μ : Measure G} [SMulInvariantMeasure Γ G μ]
    {s : Set G} {π : Measure X} [IsFiniteMeasure π] [π.IsOpenPosMeasure] {q : G → X}
    {f : J → G → ℂ} {P : J → C(X,ℂ)} {l : Filter J} {c : ℂ}

theorem nil_uniform_of_unfold (hs : IsFundamentalDomain Γ s μ)
    (hq : Measurable q) (hinv : ∀ (γ : Γ) g, q (γ • g) = q g)
    (hπ : π = (μ.restrict s).map q)
    (hi : ∀ t, Integrable (f t) μ)
    (hp : ∀ t g, P t (q g) = ∑' γ : Γ, f t (γ • g))
    (he : Equicontinuous (fun t x => P t x))
    (hw : ∀ K : C(X,ℂ), Tendsto (fun t => ∫ g, K (q g) * f t g ∂μ) l
      (𝓝 (c * ∫ x, K x ∂π))) :
    TendstoUniformly (fun t x => P t x) (fun _ => c) l := by
  refine nil_uniform_of_weak (π := π) he (fun K => ?_)
  refine (hw K).congr' (Eventually.of_forall (fun t => ?_))
  exact (nil_unfold hs hq hinv hπ (hi t) (P t).continuous.aestronglyMeasurable
    (hp t) (BoundedContinuousFunction.mkOfCompact K)).2

end Manin
