import Manin.NilGlobal
import Manin.NilIdentity

/-! Conclusion of (S) after Proposition 9.2. Keep the arithmetic factor
and the chosen direction filter when passing from the weak limit to
the translated sums. The compact quotient in the mixed-group version
is that of the group with rational torus coordinate. -/

namespace Manin

open MeasureTheory Filter Topology

variable {G A V : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace A]
    [MeasurableSpace A] [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    {Γ : Subgroup G} {D : CountingData Γ A V} {κ : V →L[ℝ] ℝ} {u : G → V} {ξ : G → A}
    {dw : Measure V} {l : Filter V}

/-- It suffices to have uniform convergence along a subgroup of right
translates. The identity already gives the unshifted count. -/
theorem translatedAlong_of_relative_uniform {N : Type*} [Group N]
    (H : GroupHeight D κ u ξ) (j : N →* G)
    (hw : ∀ (φ : A → ℂ) (ψ : V → ℂ), Continuous φ → Continuous ψ → HasCompactSupport ψ →
      TendstoUniformly (fun t k => ∑' γ : Γ, groupWeight κ u ξ φ ψ t ((γ : G) * j k))
        (fun _ => (D.beta : ℂ) * (∫ z, φ z ∂D.omega) * ∫ w, ψ w ∂dw) l)
    {J : Type*} {p : Filter J} {f : J → V} (hf : Tendsto f p l) :
    TranslatedAlong D dw p f := by
  intro φ g hφ hg hk
  have hψ : Continuous (fun v => (g v : ℂ)) := Complex.continuous_ofReal.comp hg
  have hψk : HasCompactSupport (fun v => (g v : ℂ)) :=
    hk.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have ht := ((hw φ _ hφ hψ hψk).tendsto_at (1 : N)).comp hf
  rw [integral_complex_ofReal] at ht
  refine ht.congr' (Eventually.of_forall fun i => tsum_congr fun γ => ?_)
  rw [map_one, groupWeight_one_eq_complexWeight H]
  simp [complexWeight, translatedWeight, div_eq_mul_inv, mul_assoc]

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {π : Measure X} [IsFiniteMeasure π] [π.IsOpenPosMeasure]

omit [TopologicalSpace G] [TopologicalSpace A] [MeasurableSpace A] [MeasurableSpace V] in
/-- If the periodization has already been unfolded on the compact
unipotent quotient, only its equicontinuity and weak limit are needed. -/
theorem relative_uniform_of_quotient {N : Type*} [Group N] (j : N →* G) (p : N → X)
    {φ : A → ℂ} {ψ : V → ℂ} {P : V → C(X,ℂ)} {c : ℂ}
    (hsum : ∀ t k, P t (p k) =
      ∑' γ : Γ, groupWeight κ u ξ φ ψ t ((γ : G) * j k))
    (heq : Equicontinuous (fun t x => P t x))
    (hw : ∀ K : C(X,ℂ), Tendsto (fun t => ∫ x, K x * P t x ∂π) l
      (𝓝 (c * ∫ x, K x ∂π))) :
    TendstoUniformly (fun t k => ∑' γ : Γ, groupWeight κ u ξ φ ψ t ((γ : G) * j k))
      (fun _ => c) l := by
  have ht := nil_uniform_of_weak heq hw
  simpa only [Function.comp_def, hsum] using ht.comp p

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [CompactSpace A]
    [MeasurableSpace G] [BorelSpace G] [Countable Γ] [DiscreteTopology Γ]
    [MeasurableSMul Γ G] {dg : Measure G} [SMulInvariantMeasure Γ G dg]
    [IsFiniteMeasureOnCompacts dg] {s : Set G} {act : G × A → A} {p : G → X}

/-- For a compact mixed quotient, the box estimate and the group-height
ratios give equicontinuity as in Corollary 6.4. The weak limit is written
in the order obtained by recovering the three nonnegative windows. -/
theorem translatedAlong_of_relative_weak (H : GroupHeight D κ u ξ)
    (hb : ∀ r : ℝ, BoxMass D (fun t => Metric.closedBall t r))
    (hΓ : IsClosed (Γ : Set G)) (hp : IsOpenMap p) (hc : Continuous p)
    (hs : Function.Surjective p) (hinv : ∀ (γ : Γ) g, p (γ • g) = p g)
    (hfiber : ∀ g g', p g = p g' → ∃ γ : Γ, γ • g = g')
    (hd : IsFundamentalDomain Γ s dg) (hπ : π = (dg.restrict s).map p)
    (ha : Continuous act) (h1 : ∀ y, act (1,y) = y)
    (he : ∀ g h, ξ (g*h) = act (h, ξ g))
    (hw : ∀ (φ : A → ℂ) (ψ : V → ℂ), Continuous φ → Continuous ψ → HasCompactSupport ψ →
      ∀ K : C(X,ℂ), Tendsto
        (fun t => ∫ g, K (p g) * groupWeight κ u ξ φ ψ t g ∂dg) l
        (𝓝 ((D.beta : ℂ) * (∫ x, K x ∂π) * (∫ w, ψ w ∂dw) * ∫ z, φ z ∂D.omega)))
    {J : Type*} {p' : Filter J} {f : J → V} (hf : Tendsto f p' l) :
    TranslatedAlong D dw p' f := by
  refine translatedAlong_of_relative_uniform H (MonoidHom.id G) ?_ hf
  intro φ ψ hφ hψ hk
  refine nil_uniform_groupWeight H hb hΓ hp hc hs hinv hfiber hd hπ ha h1 he hφ hψ hk ?_
  intro K
  have hval : (D.beta : ℂ) * (∫ z, φ z ∂D.omega) * (∫ w, ψ w ∂dw) * (∫ x, K x ∂π) =
      (D.beta : ℂ) * (∫ x, K x ∂π) * (∫ w, ψ w ∂dw) * (∫ z, φ z ∂D.omega) := by
    ring
  rw [hval]
  exact hw φ ψ hφ hψ hk K

end Manin
