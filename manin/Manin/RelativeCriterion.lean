import Manin.RelativeLimit
import Manin.RelativeUnfold

/-! Section 9. Pass from the actual partial-sum estimate and the
character-dependent local families to the discrete counting inputs. -/
namespace Manin

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal ComplexConjugate

variable {ι X W M : Type*} {A N : Type} [Group A] [MeasurableSpace A]
    {Γ : Subgroup A} [Countable Γ] [MeasurableSingletonClass Γ] [MeasurableSpace N] {dn : Measure N} [SFinite dn] {Y : ι → Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
    [∀ v, TopologicalSpace (Y v)] [∀ v, CompactSpace (Y v)] [∀ v, T2Space (Y v)]
    [∀ v, MeasurableSpace (Y v)] [OpensMeasurableSpace (∀ v, Y v)]
    [Group N] [TopologicalSpace N] [BorelSpace N] [MeasurableMul N]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (V : G → X → X) (Level : Subgroup G → Prop)
    {π : Measure X} [IsProbabilityMeasure π] [π.IsOpenPosMeasure]
    (m : ∀ v, Measure (Y v)) [∀ v, IsProbabilityMeasure (m v)]
    [∀ v, BorelSpace (Y v)] [∀ v, (m v).IsOpenPosMeasure]
    {h : Γ × N → ℝ} {β : ℕ} {b : ℝ≥0}
    {ω : Measure (∀ v, Y v)} {B : Set (∀ v, Y v)}
    {ν : Measure (Γ × N)} {dw : Measure W}
    {y : Γ × N → ∀ v, Y v} {u : Γ × N → W} {l : Filter W}
    {Z H : ℕ → Type*}
    [∀ n, Group (Z n)] [∀ n, TopologicalSpace (Z n)]
    [∀ n, Group (H n)] [∀ n, TopologicalSpace (H n)] [∀ n, IsTopologicalGroup (H n)]
    [∀ n, CompactSpace (H n)] [∀ n, T2Space (H n)] [∀ n, SecondCountableTopology (H n)]
    (R : ∀ n, Z n → X → X) (q : ∀ n, Z n →* H n) {d : ℕ}
    [ProperSpace W] [IsFiniteMeasureOnCompacts dw]
    (ω₀ : ∀ v, Measure (Y v)) [∀ v, IsFiniteMeasure (ω₀ v)] (L : ι → Set (X → X))

    [T2Space X] [NormedSpace ℝ W] [dn.IsHaarMeasure] [TopologicalSpace A]
    [DiscreteTopology Γ] [BorelSpace Γ]
    [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M] [LocallyCompactSpace M]
    [MeasurableSpace M] [BorelSpace M] [MeasurableMul M]
    {Λ : Subgroup N} [Countable Λ] [DiscreteTopology Λ] {Δ : Subgroup M}
    {D : CountingData Δ (∀ v, Y v) W} {κ : W →L[ℝ] ℝ} {v : M → W} {ξ : M → ∀ v, Y v}
    {act : M × (∀ v, Y v) → (∀ v, Y v)} {p : N → X} {s : Set N} {c : Γ → N → N}

theorem relative_criterion (e : Γ × N ≃ₜ M)
    (hmul : ∀ a n b m, e (a,n) * e (b,m) = e (a*b, c b n*m))
    (hc1 : ∀ n, c 1 n = n) (hlattice : ∀ a n, e (a,n) ∈ Δ ↔ n ∈ Λ)
    (hg : GroupHeight D κ v ξ)
    (hh : ∀ z, h z = Real.exp (-κ (v (e z))))
    (hv : v ∘ e = u) (hy : ξ ∘ e = y)
    (hΛ : IsClosed (Λ : Set N)) (ho : IsOpenMap p) (hc : Continuous p)
    (hs : Function.Surjective p) (hinv : ∀ (γ : Λ) n, p (γ • n) = p n)
    (hfiber : ∀ n n', p n = p n' → ∃ γ : Λ, γ • n = n')
    (hd : IsFundamentalDomain Λ s dn) (hπ : π = (dn.restrict s).map p)
    (ha : Continuous act) (h1 : ∀ z, act (1,z) = z)
    (he : ∀ g k, ξ (g*k) = act (k, ξ g))
    (hβ : D.beta = (β : ℝ)) (hres : D.omega = ω.restrict B)
    (hm : ∀ v, m v = peyreProbability (ω₀ v))
    (hω : ω = b • Measure.infinitePi m)
    (hcl : IsClopen B) (hmem : ∀ g, y g ∈ B)
    (hν : ν = ((Measure.count : Measure Γ).prod dn).withDensity (fun z => ENNReal.ofReal (h z)))
    (ht : ∀ (φ : (∀ v, Y v) → ℂ) (f : W → ℂ), Continuous φ → Continuous f →
      HasCompactSupport f → TorusPartial Γ dn (torusOriginal h u y φ f) l
        ((β : ℂ) * (∫ z in B, φ z ∂ω) * ∫ w, f w ∂dw))
    (htrans : ∀ w z, ∃ g, R 0 g w = z) (hlast : ∀ g w, R d g w = w)
    (hR : ∀ n < d, ∀ g, MeasurePreserving (R n g) π π)
    (hlev : LevelAction V Level)
    (hact : ∀ n < d, CentralAction V (R n) (R (n+1)) (q n))
    (hL : ∀ U, Level U → ∀ᶠ i in cofinite, ∀ F ∈ L i, ∃ g ∈ U, F = V g)
    (hdata : ∀ f : W → ℝ, Continuous f → HasCompactSupport f → (∀ w, 0 ≤ f w) →
      ∀ (S : Finset ι) (C : ∀ v, Set (Y v)),
        (∀ v, IsClopen (C v) ∧ (C v).Nonempty) → (∀ v ∉ S, C v = univ) →
        Set.pi univ C ⊆ B → ∀ n < d, ∀ χ ∈ phaseCharacters (H n),
        (∃ z, conj (χ (q n z)) ≠ 1) → ∀ b' : Finset ι, S ⊆ b' →
        RelativeFamily ω₀ π (fun z => p z.2) y (nilWindow (ν.restrict (y ⁻¹' Set.pi univ C)) u f) (R n)
          (fun z => conj (χ (q n z))) L b') :
    (∀ r : ℝ, BoxMass D (fun t => Metric.closedBall t r)) ∧
      TranslatedAlong D dw l id := by
  have hβ' : D.beta = ((β : ℝ≥0) : ℝ) := by simpa using hβ
  have hv' : Continuous u := hv ▸ (continuous_groupHeight hg).comp e.continuous
  have hy' : Continuous y := hy ▸ hg.continuous.comp e.continuous
  have hh' : Continuous h := by
    rw [funext hh]
    exact Real.continuous_exp.comp (κ.continuous.comp
      ((continuous_groupHeight hg).comp e.continuous)).neg
  have hn (z) : 0 ≤ h z := by rw [hh]; exact (Real.exp_pos _).le
  obtain ⟨hb,hw⟩ := relative_limit (β := (β : ℝ≥0)) (x := fun z => p z.2)
    V Level m R q ω₀ L hm hω hcl hmem hν hh'.measurable hn hv'.measurable
    (hc.measurable.comp measurable_snd)
    (measurable_pi_lambda _ fun i => ((continuous_apply i).comp hy').measurable)
    (by simpa only [NNReal.coe_natCast,Complex.ofReal_natCast] using ht)
    htrans hlast hR hlev hact hL hdata
  exact relative_unfold e hmul hc1 hlattice hg hν hh hv hy hΛ ho hc hs hinv hfiber hd hπ
    ha h1 he hβ' hres hb (fun K φ ψ hφ hψ hk => (hw K φ ψ hφ hψ hk).2)

end Manin
