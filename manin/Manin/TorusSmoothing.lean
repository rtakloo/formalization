import Manin.TorusPeriod
import Manin.TorusAveraged
import Manin.Period

/-! Proposition 8.4. A bump in any prescribed identity neighbourhood
reduces the quotient expansion to the Brauer integral. -/

namespace Manin

open MeasureTheory Set Topology Filter
open scoped ComplexConjugate

variable {G X E Z B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Z] [Fintype E] {q : G → X} {σ : E → X → ℂ} {e : E → Z → ℂ}
    {ι : G → Z} {s : Set G} {π : Measure X}
    (dg : Measure G) [IsFiniteMeasureOnCompacts dg] [Measure.IsOpenPosMeasure dg]
    (Γ : Subgroup G) [DiscreteTopology Γ] [Countable Γ] [MeasurableSMul Γ G]
    [SMulInvariantMeasure Γ G dg]

theorem exists_torus_smoothing
    (hΓ : IsClosed (Γ : Set G)) (hq : IsQuotientMap q)
    (hinv : ∀ (γ : Γ) g, q (γ • g) = q g)
    (hfib : ∀ g g', q g = q g' → ∃ γ : Γ, γ • g = g')
    (hs : IsFundamentalDomain Γ s dg) (hπ : π = (dg.restrict s).map q)
    (hσ : ∀ i, Continuous (σ i)) (he : ∀ i, IsLocallyConstant (e i))
    (hι : Continuous ι) (hχ : ∀ i g, e i (ι g) = σ i (q g)) (h1 : ∀ i, σ i (q 1) = 1)
    {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ f : G → ℝ, Continuous f ∧ HasCompactSupport f ∧ (∀ g, 0 ≤ f g) ∧
      tsupport f ⊆ U ∧ (∫ g, f g ∂dg) = 1 ∧
      ∃ P : X → ℂ, Continuous P ∧ HasCompactSupport P ∧
        (∀ g, P (q g) = (periodize Γ f g : ℂ)) ∧
        ∀ i, (∫ x, P x * conj (σ i x) ∂π) = 1 := by
  obtain ⟨f,hf,hk,hn,hu,hm,_,hc⟩ := exists_torus_bump dg
    (χ := fun i g => σ i (q g)) he hι hχ h1 hU
  obtain ⟨P,hP,hK,hp,hi⟩ := exists_torus_unfold Γ hΓ hq hinv hfib hs hπ hf hk
  refine ⟨f,hf,hk,hn,hu,hm,P,hP,hK,fun g => ?_,fun i => ?_⟩
  · rw [hp,periodize,Complex.ofReal_tsum]
    rfl
  · exact (hi _ (Complex.continuous_conj.comp (hσ i))).trans (hc i)

variable [CompactSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {ω : Measure Z} [IsFiniteMeasure ω] {ev : B → Z → ℂ}
    {sT β : ℕ} {φ : Z → ℂ} {Y V : Type*} [MeasurableSpace Y]
    {a : Y → G} {w : V → Y → ℂ} {ν : Measure Y} {l : Filter V} {J : ℂ}

theorem torus_smoothed
    (hΓ : IsClosed (Γ : Set G)) (hq : IsQuotientMap q)
    (hinv : ∀ (γ : Γ) g, q (γ • g) = q g)
    (hfib : ∀ g g', q g = q g' → ∃ γ : Γ, γ • g = g')
    (hs : IsFundamentalDomain Γ s dg) (hπ : π = (dg.restrict s).map q)
    (hσ : ∀ i, Continuous (σ i)) (he : ∀ i, IsLocallyConstant (e i))
    (hι : Continuous ι) (hχ : ∀ i g, e i (ι g) = σ i (q g)) (h1 : ∀ i, σ i (q 1) = 1)
    (hbm : MeasurableSet (brauerSet ev))
    (hsum : ∀ z, (sT : ℂ) * (∑ i, e i z) =
      (brauerSet ev).indicator (fun _ => (β : ℂ)) z) (hφ : Continuous φ)
    (hexp : ∀ P : X → ℂ, Continuous P → HasCompactSupport P →
      Tendsto (fun t => ∫ y, P (q (a y)) * w t y ∂ν) l
        (𝓝 ((sT : ℂ) * (∑ i, (∫ x, P x * conj (σ i x) ∂π) *
          (∫ z, φ z * e i z ∂ω)) * J)))
    {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ f : G → ℝ, Continuous f ∧ HasCompactSupport f ∧ (∀ g, 0 ≤ f g) ∧
      tsupport f ⊆ U ∧ (∫ g, f g ∂dg) = 1 ∧
      Tendsto (fun t => ∫ y, (periodize Γ f (a y) : ℂ) * w t y ∂ν) l
        (𝓝 ((β : ℂ) * (∫ z in brauerSet ev, φ z ∂ω) * J)) := by
  obtain ⟨f,hf,hk,hn,hu,hm,P,hP,hK,hp,hc⟩ :=
    exists_torus_smoothing dg Γ hΓ hq hinv hfib hs hπ hσ he hι hχ h1 hU
  refine ⟨f,hf,hk,hn,hu,hm,?_⟩
  have ht := hexp P hP hK
  have hmain := torus_averaged ω hbm (fun i => (he i).continuous) hsum hφ
    (c := fun i => ∫ x, P x * conj (σ i x) ∂π) hc J
  rw [hmain] at ht
  simpa only [hp] using ht

end Manin
