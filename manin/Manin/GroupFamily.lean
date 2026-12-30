import Manin.GroupAverage
import Manin.RightLevel
import Manin.BumpFamily

/-! §4. In (G), reduce the remaining comparison to a claim about
the periodized test. Allow a fixed neighborhood of the identity,
for instance the common kernel of the surviving characters. -/

namespace Manin

open MeasureTheory Filter Set Topology

variable {K A V ι : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K]
    [TopologicalSpace A] [MeasurableSpace A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V]

def LevelBump (dg : Measure K) (Level : Subgroup K → Prop) (U₀ : Set K) (f : K → ℝ) : Prop :=
  Continuous f ∧ HasCompactSupport f ∧ (∀ k, 0 ≤ f k) ∧ (∫ k, f k ∂dg) = 1 ∧
    tsupport f ⊆ U₀ ∧ ∃ H : Subgroup K, Level H ∧ IsCompact (H : Set K) ∧
      ∀ x, ∀ k ∈ H, f (x * k) = f x

variable [IsTopologicalGroup K] [BorelSpace K] [MeasurableMul K] [T2Space K]
    [LocallyCompactSpace K] [CompactSpace A] [BorelSpace V]
    {Γ : Subgroup K} [DiscreteTopology Γ] {D : CountingData Γ A V}
    {κ : V →L[ℝ] ℝ} {u : K → V} {ξ : K → A}
    (H : GroupHeight D κ u ξ) (dg : Measure K) [dg.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts dg] [dg.IsOpenPosMeasure]
    {ν : Measure K} (hν : ν = dg.withDensity (fun g => ENNReal.ofReal (Real.exp (-κ (u g)))))
    (hΓ : IsClosed (Γ : Set K)) (hb : VolumeBoxBound ν u)
    {act : K × A → A} (ha : Continuous act) (h1 : ∀ y, act (1,y) = y)
    (he : ∀ k (x : Γ), ξ ((x : K) * k) = act (k,D.adelic x))
    {Level : Subgroup K → Prop}
    (hl : ∀ W ∈ 𝓝 (1 : K), ∃ J : Subgroup K, Level J ∧ IsCompact (J : Set K) ∧ (J : Set K) ⊆ W)
    {U₀ : Set K} (hU : U₀ ∈ 𝓝 (1 : K))

noncomputable def groupFamily : SmoothingFamily D κ K where
  h k x := u ((x : K) * k)
  orbit k x := ξ ((x : K) * k)
  act := act
  continuous_act := ha
  act_one := h1
  ratios := H.ratios
  height_one := groupHeight_one H
  orbit_eq := he
  bumps := {μ | ∃ f, LevelBump dg Level U₀ f ∧ μ = bumpMeasure dg f}
  probability := by
    rintro μ ⟨f, ⟨hf, _, hn, hnorm, _⟩, rfl⟩
    exact isProbabilityMeasure_bumpMeasure hf hn hnorm
  small := by
    intro U h
    obtain ⟨f,hf,hk,hn,hnorm,hs,_,hj⟩ := exists_rightLevel_bump dg hl (inter_mem h hU)
    refine ⟨bumpMeasure dg f, ⟨f, ⟨hf,hk,hn,hnorm,fun _ hx => (hs hx).2,hj⟩, rfl⟩, ?_⟩
    filter_upwards [ae_mem_tsupport_bumpMeasure (dg := dg) hf] with k hk
    exact (hs hk).1
  bounded := by
    rintro μ ⟨f, ⟨hf,hk,hn,_⟩, rfl⟩
    exact smoothedBound_of_groupHeight H dg hf hn hk hν hΓ hb

/-- The comparison still needed in the group case of Proposition 4.3. -/
def PeriodComparison (dg : Measure K) (Level : Subgroup K → Prop) (U₀ : Set K)
    (Γ : Subgroup K) (ν : Measure K) (u : K → V) (ξ : K → A)
    (l : Filter ι) (t : ι → V) (mean : (A → ℂ) → (V → ℝ) → V → ℂ) : Prop :=
  ∀ f, LevelBump dg Level U₀ f → ∀ (φ : A → ℂ) (ψ : V → ℝ), Continuous φ →
    Continuous ψ → HasCompactSupport ψ → Tendsto
      (fun i => (∫ g, (periodize Γ f g : ℂ) * φ (ξ g) * (ψ (u g - t i) : ℂ) ∂ν)
        - mean φ ψ (t i)) l (𝓝 0)

theorem bumpError_of_periodComparison {l : Filter ι} {t : ι → V}
    {mean : (A → ℂ) → (V → ℝ) → V → ℂ}
    (hc : PeriodComparison dg Level U₀ Γ ν u ξ l t mean) :
    BumpError (groupFamily H dg hν hΓ hb ha h1 he hl hU) l t mean := by
  rintro μ ⟨f, hf, rfl⟩ φ ψ hφ hψ hk
  have hi := integral_transportedSum_group H dg hf.1 hf.2.2.1 hf.2.1 hν hφ hψ hk
  exact (hc f hf φ ψ hφ hψ hk).congr' (Eventually.of_forall fun i =>
    congrArg (fun z => z - mean φ ψ (t i)) (hi (t i)).symm)

end Manin
