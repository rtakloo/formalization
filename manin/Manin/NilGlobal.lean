import Manin.NilWeakUniform
import Manin.NilEquicontinuity
import Manin.NilSupport

/-! Corollary 6.4. From the adelic mean to uniform convergence of
the lattice sums, using compact representatives and the §4 estimate. -/
namespace Manin
open MeasureTheory Filter Topology

variable {G X A V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    {Γ : Subgroup G} {D : CountingData Γ A V} {κ : V →L[ℝ] ℝ} {u : G → V} {ξ : G → A}
    {φ : A → ℂ} {ψ : V → ℂ} {act : G × A → A} {p : G → X}

omit [IsTopologicalGroup G] [CompactSpace A] in
theorem nil_groupWeight_continuous (H : GroupHeight D κ u ξ)
    (hφ : Continuous φ) (hψ : Continuous ψ) (t : V) :
    Continuous (groupWeight κ u ξ φ ψ t) := by
  have hu := continuous_groupHeight H
  exact ((Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (κ.continuous.comp hu).neg)).mul
      (hφ.comp H.continuous)).mul (hψ.comp (hu.sub continuous_const))

variable [MeasurableSpace G] [BorelSpace G] [Countable Γ] [DiscreteTopology Γ]
    [MeasurableSMul Γ G] {dg : Measure G} [SMulInvariantMeasure Γ G dg]
    [IsFiniteMeasureOnCompacts dg] {s : Set G}
    {π : Measure X} [IsFiniteMeasure π] [π.IsOpenPosMeasure] {l : Filter V} {c : ℂ}

theorem nil_uniform_groupWeight (H : GroupHeight D κ u ξ)
    (hb : ∀ r : ℝ, BoxMass D (fun t => Metric.closedBall t r))
    (hΓ : IsClosed (Γ : Set G)) (hp : IsOpenMap p) (hc : Continuous p)
    (hs : Function.Surjective p) (hinv : ∀ (γ : Γ) g, p (γ • g) = p g)
    (hfiber : ∀ g g', p g = p g' → ∃ γ : Γ, γ • g = g')
    (hd : IsFundamentalDomain Γ s dg) (hπ : π = (dg.restrict s).map p)
    (ha : Continuous act) (h1 : ∀ y, act (1,y) = y)
    (he : ∀ g h, ξ (g*h) = act (h, ξ g))
    (hφ : Continuous φ) (hψ : Continuous ψ) (hk : HasCompactSupport ψ)
    (hw : ∀ K : C(X,ℂ), Tendsto
      (fun t => ∫ g, K (p g) * groupWeight κ u ξ φ ψ t g ∂dg) l
      (𝓝 (c * ∫ x, K x ∂π))) :
    TendstoUniformly (fun t g => ∑' γ : Γ, groupWeight κ u ξ φ ψ t ((γ : G) * g))
      (fun _ => c) l := by
  have hf := nil_groupWeight_continuous H hφ hψ
  have hK := hasCompactSupport_groupWeight H hp hs hfiber φ hk
  choose P hP hsum using fun t =>
    exists_nil_periodization Γ hΓ (hK t) (hf t) (hp.isQuotientMap hc hs) hfiber
  have hts (t g) : HasSum (fun γ : Γ => groupWeight κ u ξ φ ψ t ((γ : G) * g))
      (P t (p g)) := by
    rw [hsum]
    exact (summable_groupWeight H φ hk t g).hasSum
  have heq := nil_group_equicontinuous H hb hp hs ha h1 he hφ hψ hk hts
  have hi (t) : Integrable (groupWeight κ u ξ φ ψ t) dg :=
    (hf t).integrable_of_hasCompactSupport (hK t)
  have ht := nil_uniform_of_unfold (P := fun t => ⟨P t,hP t⟩) hd hc.measurable hinv
    hπ hi hsum heq hw
  simpa only [Function.comp_def, ContinuousMap.coe_mk, hsum] using ht.comp p

end Manin
