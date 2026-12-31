import Manin.BigCoefficient
import Manin.BigProjectedTests
import Mathlib.Topology.Metrizable.Urysohn

/-! Theorem 10.1. Pass from the group marginals in Proposition 11.1
to tightness on the base. Only fixed finite sets of places occur in the
convergence hypotheses. The good-place tails are controlled separately. -/
namespace Manin
open MeasureTheory Set Filter Topology Asymptotics
open scoped ENNReal

variable {ι : Type*} [Countable ι] {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] [∀ i, T2Space (Y i)] [∀ i, LocallyCompactSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)] [∀ i, SecondCountableTopology (Y i)]
    (U : ∀ i, Set (Y i))
    {J : Type*} [Fintype J] [Nonempty J] (ℓ κ : J → ℝ)
    {G X T : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [MeasurableMul G]
    [DecidableEq T] [Nonempty T]
    (μ : Measure G) [μ.IsMulLeftInvariant] (i : X → G) (q : X → T)
    (j : T → RestrictedProduct Y U cofinite) (π : G → RestrictedProduct Y U cofinite)
    (r : RestrictedProduct Y U cofinite → G → RestrictedProduct Y U cofinite)
    (Ω : Set G) (H : G → ℝ) (A : ℝ → Finset X)
    (ρ : ↥(bigCritical ℓ κ) → ℝ) (ζ : ↥(bigCritical ℓ κ) → ι → ℝ)
    (I : ι → ℝ) (D : T → ι → ℝ)
    {N : Type*} [MeasurableSpace N] (ν : Measure N) (L : T → N → ℝ)

variable {O : ι → Type*} [∀ v, TopologicalSpace (O v)] [∀ v, MeasurableSpace (O v)]
    [∀ v, BorelSpace (O v)] [∀ v, SecondCountableTopology (O v)]

theorem big_projected_count {m K : ℝ}
    (hℓ : ∀ z, 0 < ℓ z) (hκ : ∀ z, 0 < κ z)
    (hm : 0 < m) (hmin : ∀ g, m ≤ H g)
    (hA : ∀ B x, x ∈ A B ↔ H (i x) ≤ B)
    (hr : Continuous (Function.uncurry r))
    (he : ∀ x k, r (π (i x * k)) k = j (q x))
    (hj : ∀ C, IsCompact C → (j ⁻¹' C).Finite)
    (hk : IsCompact (closure Ω)) (ho : MeasurableSet Ω) (hf : μ Ω ≠ ∞) (hp : 0 < μ.real Ω)
    (hd : Pairwise fun x y => Disjoint (bigPackingTranslate i Ω x) (bigPackingTranslate i Ω y))
    (hK : 0 < K) (hdist : ∀ x, ∀ k ∈ Ω, H (i x * k) ≤ K * H (i x))
    (hρ : ∀ j, 0 < ρ j) (hζ : ∀ j v, 0 < ζ j v)
    (h : BigAngularInput ℓ κ ρ ζ I μ H)
    (ht : ∀ t, BigAngularInput ℓ κ ρ ζ (D t) ν (L t))
    (P : ∀ v, Measure (O v)) [∀ v, IsProbabilityMeasure (P v)]
    (e : ∀ v, C(O v,Y v)) {x : ∀ v, G → O v} (hx : ∀ v, Measurable (x v))
    (hπ : ∀ g v, π g v = e v (x v g))
    (hl : ∀ s : Finset ι, Tendsto (fun B : ℝ =>
      bigWeakMeasure ((ProbabilityTheory.cond μ {g | H g ≤ B}).map (fun g (v : s) => x v g)))
      atTop (𝓝 (bigWeakMeasure (Measure.pi (fun v : s => P v)))))
    (s₀ : Finset ι) (hu : ∀ v ∉ s₀, IsCompact (U v))
    {w : ι → ℝ} (hw : ∀ v, 0 ≤ w v) (hs : Summable w)
    (d : ∀ v, v ∉ s₀ →
      BigPlace μ (bigBall H) ((fun g => π g v) ⁻¹' (U v)ᶜ) (bigA ℓ κ) (w v))
    (hN : ∀ t, Tendsto (fun B => ((A B).filter fun x => q x = t).card /
      ν.real (bigBall (L t) B)) atTop (𝓝 1)) :
    let c := fun t => bigCoefficient ℓ κ ρ ζ (D t)
    (∀ t, 0 < c t ∧ HasProd (fun v => D t v / I v) (c t / bigCoefficient ℓ κ ρ ζ I)) ∧
    Summable c ∧ 0 < ∑' t, c t ∧
      (fun B => ((A B).card : ℝ)) ~[atTop]
        (fun B => (∑' t, c t) * bigScale (bigA ℓ κ) (bigB ℓ κ) B) := by
  have hV := big_coefficient_volume hℓ hκ hρ hζ h
  have hW := fun t => big_coefficient_volume hℓ hκ hρ hζ (ht t)
  refine ⟨fun t => ⟨(hW t).2.1,big_coefficient_ratio hℓ hκ hρ hζ h (ht t)⟩,?_⟩
  let Q := fun v => (P v).map (e v)
  letI : ∀ v, IsProbabilityMeasure (Q v) :=
    fun v => isProbabilityMeasure_map (e v).continuous.measurable.aemeasurable
  refine big_application U ℓ κ μ i q j π r Ω H A
    (fun t => bigCoefficient ℓ κ ρ ζ (D t)) (fun t B => ν.real (bigBall (L t) B))
    hℓ hκ hm hmin hA hr he hj hk ho hf hp hd hK hdist hV.1 hV.2.1 hV.2.2
    Q ?_ ?_ s₀ hu hw hs d
    (fun t => (hW t).2.1) (fun t => (hW t).2.2) hN
  · intro v
    simp_rw [hπ]
    exact (e v).continuous.measurable.comp (hx v)
  · intro v f hfc hfk _
    simp_rw [hπ]
    exact big_projected_marginal P hx e v hl hfc hfk

end Manin
