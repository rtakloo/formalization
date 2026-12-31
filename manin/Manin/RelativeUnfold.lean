import Manin.RelativeCounting
import Manin.RelativeLattice
import Manin.RelativeQuotient
import Manin.RelativePositive

/-! Conclusion in (S). The quotient map, fundamental domain and mass
are all constructed from those of the unipotent subgroup. -/
namespace Manin
open MeasureTheory Filter Topology
open scoped NNReal

variable {T N G X A V : Type*}
    [Group T] [TopologicalSpace T] [DiscreteTopology T] [Countable T]
    [MeasurableSpace T] [BorelSpace T]
    [Group N] [TopologicalSpace N] [MeasurableSpace N] [BorelSpace N] [MeasurableMul N]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableMul G]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V] [MeasurableSpace V] [BorelSpace V]
    {Γ : Subgroup N} [Countable Γ] [DiscreteTopology Γ] {Δ : Subgroup G}
    {D : CountingData Δ A V} {κ : V →L[ℝ] ℝ} {v : G → V} {ξ : G → A}
    {dw : Measure V} {l : Filter V} {act : G × A → A} {q : N → X} {s : Set N}
    {π : Measure X} [IsProbabilityMeasure π] [π.IsOpenPosMeasure]
    {dn : Measure N} [dn.IsHaarMeasure] [SFinite dn] {c : T → N → N}
    {ν : Measure (T × N)} {h : T × N → ℝ} {y : T × N → A} {w : T × N → V}
    {β : ℝ≥0} {ω : Measure A} {B : Set A}

theorem relative_unfold (e : T × N ≃ₜ G)
    (hmul : ∀ a n b m, e (a,n) * e (b,m) = e (a*b, c b n*m))
    (hc1 : ∀ n, c 1 n = n) (hlattice : ∀ a n, e (a,n) ∈ Δ ↔ n ∈ Γ)
    (H : GroupHeight D κ v ξ)
    (hν : ν = ((Measure.count : Measure T).prod dn).withDensity (fun z => ENNReal.ofReal (h z)))
    (hh : ∀ z, h z = Real.exp (-κ (v (e z))))
    (hv : v ∘ e = w) (hy : ξ ∘ e = y)
    (hΓ : IsClosed (Γ : Set N)) (ho : IsOpenMap q) (hc : Continuous q)
    (hs : Function.Surjective q) (hinv : ∀ (γ : Γ) n, q (γ • n) = q n)
    (hfiber : ∀ n m, q n = q m → ∃ γ : Γ, γ • n = m)
    (hd : IsFundamentalDomain Γ s dn) (hπ : π = (dn.restrict s).map q)
    (ha : Continuous act) (h1 : ∀ z, act (1,z) = z)
    (he : ∀ g k, ξ (g*k) = act (k, ξ g))
    (hβ : D.beta = (β : ℝ)) (hω : D.omega = ω.restrict B)
    (hb : VolumeBoxBound ν w)
    (hw : ∀ (K : C(X,ℂ)) (φ : A → ℂ) (ψ : V → ℂ), Continuous φ → Continuous ψ →
      HasCompactSupport ψ →
      Tendsto (fun t => ∫ z, K (q z.2) * φ (y z) * ψ (w z - t) ∂ν) l
        (𝓝 ((((β : ℝ) : ℂ) * (∫ z, K z ∂π) * (∫ z, ψ z ∂dw)) * ∫ z in B, φ z ∂ω))) :
    (∀ r : ℝ, BoxMass D (fun t => Metric.closedBall t r)) ∧
      TranslatedAlong D dw l id := by
  let p : G → X := fun g => q (e.symm g).2
  have hpq : ∀ a n, p (e (a,n)) = q n := by
    intro a n
    simp only [p,e.symm_apply_apply]
  obtain ⟨hop,hcp,hsp,hinvp,hfp⟩ :=
    relative_mixed_quotient e hmul hc1 hlattice hpq ho hc hs hinv hfiber
  letI := relative_mixed_discrete e hlattice
  letI := relative_mixed_countable e hlattice
  letI : (((Measure.count : Measure T).prod dn).map e.toMeasurableEquiv).IsHaarMeasure :=
    relative_mixed_haar e dn hmul
  have hΔ := relative_mixed_closed e hlattice hΓ
  have hdom := relative_mixed_domain e.toMeasurableEquiv hmul hc1 hlattice hd
  have hnorm := hπ.trans (relative_mixed_normalization (dn := dn) (s := s)
    e.toMeasurableEquiv hcp.measurable hpq).symm
  have hx : p ∘ e = fun z => q z.2 := funext fun z => hpq z.1 z.2
  refine relative_counting e.toMeasurableEquiv H hν hh hv hx hy hΔ hop hcp hsp hinvp hfp
    hdom hnorm ha h1 he hb ?_
  rw [hβ,hω]
  exact hw

end Manin
