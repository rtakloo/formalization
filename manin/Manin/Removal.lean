import Manin.UniformTransport

/-! §4, p. 30. The filter of centers may express uniformity in the
direction or divergence of every pairing. The limit of the comparison
mean (4.5) and the comparison error (4.7) are distinct hypotheses. -/

namespace Manin

open Filter MeasureTheory Set Topology

variable {P A V K ι : Type*} [MeasurableSpace A] [TopologicalSpace A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    {D : CountingData P A V} {dt : Measure V} {l : Filter ι} {t : ι → V}

/-- The real height-test version of (4.1) along any filter of translates. -/
def TranslatedAlong (D : CountingData P A V) (dt : Measure V) (l : Filter ι) (t : ι → V) : Prop :=
  ∀ (φ : A → ℂ) (g : V → ℝ), Continuous φ → Continuous g → HasCompactSupport g →
    Tendsto (fun i => ∑' x, translatedWeight D φ g (t i) x) l
      (𝓝 ((D.beta : ℂ) * (∫ a, φ a ∂D.omega) * ((∫ w, g w ∂dt : ℝ) : ℂ)))

omit [NormedSpace ℝ V] in
theorem translatedAlong_comp {ι' : Type*} {l' : Filter ι'} {f : ι' → ι}
    (ht : TranslatedAlong D dt l t) (hf : Tendsto f l' l) :
    TranslatedAlong D dt l' (fun i => t (f i)) :=
  fun φ g hφ hg hc => (ht φ g hφ hg hc).comp hf

variable [TopologicalSpace K] [Monoid K] [MeasurableSpace K]
    {κ : V →L[ℝ] ℝ} {h : K → P → V} {orbit : K → P → A}

/-- The limit of the adelic mean for every product test, equation (4.5).
Identifying the mean with (4.4) is part of the arithmetic application. -/
def MeanLimit (D : CountingData P A V) (dt : Measure V) (l : Filter ι) (t : ι → V)
    (mean : (A → ℂ) → (V → ℝ) → V → ℂ) : Prop :=
  ∀ (φ : A → ℂ) (g : V → ℝ), Continuous φ → Continuous g → HasCompactSupport g →
    Tendsto (fun i => mean φ g (t i)) l
      (𝓝 ((D.beta : ℂ) * (∫ a, φ a ∂D.omega) * ((∫ w, g w ∂dt : ℝ) : ℂ)))

/-- For each neighborhood and test, one fixed probability bump with
the comparison estimate (4.7) suffices. The error can depend on that bump. -/
def SmallBumpComparison (κ : V →L[ℝ] ℝ) (h : K → P → V) (orbit : K → P → A)
    (l : Filter ι) (t : ι → V) (mean : (A → ℂ) → (V → ℝ) → V → ℂ) : Prop :=
  ∀ (φ : A → ℂ) (g : V → ℝ), Continuous φ → Continuous g → HasCompactSupport g →
    ∀ U ∈ 𝓝 (1 : K), ∃ μ : Measure K, IsProbabilityMeasure μ ∧ (∀ᵐ k ∂μ, k ∈ U) ∧
      Tendsto (fun i => (∫ k, transportedSum κ h orbit φ g (t i) k ∂μ) - mean φ g (t i)) l (𝓝 0)

variable [ProperSpace V] [CompactSpace A] [LocallyCompactSpace K] [OpensMeasurableSpace K]

/-- Remove the smoothing measure. Integrability for each compactly
supported probability follows from finite height windows. -/
theorem translatedAlong_of_comparison
    (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x))
    (hb : ∀ r : ℝ, BoxMass D (fun t => Metric.closedBall t r))
    {act : K × A → A} (ha : Continuous act) (ha1 : ∀ y, act (1,y) = y)
    (hr : LocalMetricRatios h orbit) (h1 : ∀ x, h 1 x = D.multiheight x)
    (ho : ∀ k x, orbit k x = act (k,D.adelic x))
    {mean : (A → ℂ) → (V → ℝ) → V → ℂ}
    (hm : MeanLimit D dt l t mean) (hs : SmallBumpComparison κ h orbit l t mean) :
    TranslatedAlong D dt l t := by
  have ho1 : ∀ x, orbit 1 x = D.adelic x := fun x => (ho 1 x).trans (ha1 _)
  intro φ g hφ hg hc
  have hu := uniform_transport hh hb ha ha1 hr h1 ho1 ho hφ hg hc
  let S := fun i => transportedSum κ h orbit φ g (t i)
  have hl : Tendsto (fun i => S i 1) l
      (𝓝 ((D.beta : ℂ) * (∫ a, φ a ∂D.omega) * ((∫ w, g w ∂dt : ℝ) : ℂ))) := by
    refine tendsto_of_small_averages_sub (S := S) ?_ (hm φ g hφ hg hc) ?_
    · intro ε hε
      filter_upwards [hu ε hε] with k hk i
      exact hk (t i)
    intro U hU
    obtain ⟨L, hL, hn⟩ := exists_compact_mem_nhds (1 : K)
    obtain ⟨μ, hp, hμ, he⟩ := hs φ g hφ hg hc (U ∩ L) (inter_mem hU hn)
    letI : IsProbabilityMeasure μ := hp
    refine ⟨μ, hp, hμ.mono (fun _ hk => hk.1), fun i => ?_, he⟩
    exact integrable_transportedSum hh ha hr h1 ho hφ hg hc hL (hμ.mono fun _ hk => hk.2) (t i)
  refine hl.congr' (Eventually.of_forall fun i => ?_)
  exact tsum_congr fun x => transportedWeight_one hh h1 ho1 φ g (t i) x

end Manin
