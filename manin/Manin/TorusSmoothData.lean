import Manin.TorusAdelic
import Manin.TorusPeriodBound
import Manin.TorusSmoothing

/-! Proposition 8.4. Realize the two families of averages needed for
removal of smoothing. The absolute estimate may depend on the bump. -/

namespace Manin

open MeasureTheory Filter Topology Set
open scoped ComplexConjugate

variable {K N H L W V : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [MeasurableSpace N] [TopologicalSpace H] [T2Space H] [CompactSpace H]
    [MeasurableSpace H] [NormedAddCommGroup L] [NormedSpace ℝ L] [LocallyCompactSpace L]
    [MeasurableSpace L] [BorelSpace L] [BorelSpace (H × L)]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W]
    {ν : Measure (K × N)} {a : K × N → H} {u : K × N → W} {q : K → H × L}
    (dk : Measure K) [IsFiniteMeasureOnCompacts dk] [Measure.IsOpenPosMeasure dk]
    (D : W ≃L[ℝ] V × L) (Γ : Subgroup K) [DiscreteTopology Γ]
    (hΓ : IsClosed (Γ : Set K)) (hq : IsQuotientMap q)
    (hinv : ∀ (γ : Γ) g, q (γ • g) = q g)
    (hfib : ∀ g g', q g = q g' → ∃ γ : Γ, γ • g = g')
    (hrel : ∀ y : K × N, q y.1 = (a y,(D (u y)).2))
    (hb : VolumeBoxBound ν u) (hu : Measurable u) (ha : Measurable a)

include hΓ hq hinv hfib hrel hb hu ha

theorem torus_smooth_bound :
    TorusSmoothBound Γ dk ν (fun y => (D (u y)).1) := by
  intro b hc hk hn U hU
  obtain ⟨f,hf,hfk,hfn,hs,hm⟩ := exists_normalized_bump dk 1 hU
  have hbk : HasCompactSupport (fun v => (b v : ℂ)) :=
    hk.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  obtain ⟨M,hM⟩ := torus_period_bound D Γ hΓ hq hinv hfib (τ := Prod.fst)
    hrel hb hu ha hf hfk (φ := fun _ => 1) measurable_const
    (fun _ => (norm_one (α := ℂ)).le) (Complex.continuous_ofReal.comp hc) hbk
  have he (t : V) (p : K × N) :
      ‖periodize Γ f p.1 • ((1 : ℂ) * (b ((D (u p)).1 - t) : ℂ))‖ =
        periodize Γ f p.1 • b ((D (u p)).1 - t) := by
    rw [one_mul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (hn _),
      Real.norm_of_nonneg (periodize_nonneg Γ hfn _),smul_eq_mul]
  refine ⟨f,hf,hfk,hfn,hs,hm,fun t => ?_,M,fun t => ?_⟩
  · simpa only [Function.comp_apply,he] using (hM t).1.norm
  · simpa only [Function.comp_apply,he] using (hM t).2

variable {Z B E : Type*} [Fintype E] [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] {ω : Measure Z} [IsFiniteMeasure ω]
    {ev : B → Z → ℂ} {e : E → Z → ℂ} {σ : E → H × L → ℂ} {sT β : ℕ}
    {ι : K → Z} {s : Set K} {π : Measure (H × L)} {φ : Z → ℂ} {Φ : K × N → ℂ}
    {ψ : V → ℂ} {l : Filter V} {J : ℂ} {M : ℝ}
    [Countable Γ] [MeasurableSMul Γ K] [SMulInvariantMeasure Γ K dk]

theorem torus_smooth_limit
    (hs : IsFundamentalDomain Γ s dk) (hπ : π = (dk.restrict s).map q)
    (hσ : ∀ i, Continuous (σ i)) (he : ∀ i, IsLocallyConstant (e i))
    (hι : Continuous ι) (hχ : ∀ i g, e i (ι g) = σ i (q g)) (h1 : ∀ i, σ i (q 1) = 1)
    (hbm : MeasurableSet (brauerSet ev))
    (hsum : ∀ z, (sT : ℂ) * (∑ i, e i z) =
      (brauerSet ev).indicator (fun _ => (β : ℂ)) z)
    (hφ : Continuous φ) (hΦ : Measurable Φ) (hM : ∀ y, ‖Φ y‖ ≤ M)
    (hψ : Continuous ψ) (hk : HasCompactSupport ψ)
    (hexp : ∀ P : H × L → ℂ, Continuous P → HasCompactSupport P →
      Tendsto (fun t => ∫ y, P (a y,(D (u y)).2) * Φ y * ψ ((D (u y)).1 - t) ∂ν) l
        (𝓝 ((sT : ℂ) * (∑ i, (∫ z, P z * conj (σ i z) ∂π) *
          (∫ z, φ z * e i z ∂ω)) * J))) :
    TorusSmoothLimit Γ dk ν (fun y => (D (u y)).1) Φ ψ l
      ((β : ℂ) * (∫ z in brauerSet ev, φ z ∂ω) * J) := by
  intro U hU
  obtain ⟨f,hf,hfk,hfn,hfu,hm,ht⟩ := torus_smoothed dk Γ hΓ hq hinv hfib hs hπ
    hσ he hι hχ h1 hbm hsum hφ (ν := ν) (a := Prod.fst)
    (w := fun t y => Φ y * ψ ((D (u y)).1 - t)) (J := J) (l := l)
    (fun P hp hc => by simpa only [hrel,mul_assoc] using hexp P hp hc) hU
  obtain ⟨_,hi⟩ := torus_period_bound D Γ hΓ hq hinv hfib (τ := Prod.fst)
    hrel hb hu ha hf hfk hΦ hM hψ hk
  refine ⟨f,hf,hfk,hfn,hfu,hm,fun t => (hi t).1,?_⟩
  simpa only [Complex.real_smul] using ht

end Manin
