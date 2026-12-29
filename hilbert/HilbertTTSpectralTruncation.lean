import HilbertMixedMellinBands
import HilbertSpectralAxes

/-! §26, lines 5843–5847. Restrict only the first torus to the closed
norm window. The finite spectral pairing retains a full second period.
A single power of decay at each end suffices for absolute convergence
on the idèle class measure induced by a fundamental domain. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset Filter Topology
open scoped Classical ComplexConjugate ENNReal
attribute [local instance] mixedIdeleMeas mixedIdeleBorel mixedTorusAction mixedTorusVAdd
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable finiteGroupTop
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
variable {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "Y" => mellinClass F
local notation "U" => (AdeleRing (𝓞 F) F)ˣ

def ttTorusWindow (T : ℝ) : Set Y :=
  (mellinClassNorm (F:=F)) ⁻¹' Set.Icc T⁻¹ T

theorem tt_torus_measurable (T : ℝ) : MeasurableSet (ttTorusWindow (F:=F) T) :=
  measurableSet_Icc.preimage mixed_class_norm_measurable

theorem tt_torus_exhaust (y : Y) :
    ∀ᶠ T in atTop, y ∈ ttTorusWindow (F:=F) T := by
  have hp := mellinClassNorm_pos (F:=F) y
  filter_upwards [eventually_ge_atTop (mellinClassNorm (F:=F) y),
    eventually_ge_atTop (mellinClassNorm (F:=F) y)⁻¹] with T h ht
  exact ⟨(inv_anti₀ (inv_pos.mpr hp) ht).trans_eq (inv_inv _),h⟩

theorem tt_torus_first_limit (dm : Measure Y) [SFinite dm]
    (g : Y × Y → ℂ) (hg : Integrable g (dm.prod dm)) :
    Tendsto (fun T => ∫ z, g z ∂(dm.restrict (ttTorusWindow (F:=F) T)).prod dm)
      atTop (𝓝 (∫ z, g z ∂dm.prod dm)) := by
  let s := fun T : ℝ => ttTorusWindow (F:=F) T ×ˢ (Set.univ : Set Y)
  have hs (T) : MeasurableSet (s T) := (tt_torus_measurable T).prod MeasurableSet.univ
  have h : Tendsto (fun T => ∫ z, (s T).indicator g z ∂dm.prod dm)
      atTop (𝓝 (∫ z, g z ∂dm.prod dm)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖g z‖)
      (Eventually.of_forall fun T => hg.aestronglyMeasurable.indicator (hs T))
      (Eventually.of_forall fun T => Eventually.of_forall fun z => ?_) hg.norm
      (Eventually.of_forall fun z => ?_)
    · by_cases hz : z ∈ s T
      · rw [Set.indicator_of_mem hz]
      rw [Set.indicator_of_not_mem hz,norm_zero]
      exact norm_nonneg _
    · apply tendsto_const_nhds.congr'
      filter_upwards [tt_torus_exhaust (F:=F) z.1] with T hT
      exact (Set.indicator_of_mem (show z ∈ s T from ⟨hT,Set.mem_univ _⟩) g).symm
  refine h.congr' (Eventually.of_forall fun T => ?_)
  rw [integral_indicator (hs T)]
  unfold s
  rw [← Measure.prod_restrict,Measure.restrict_univ]

variable [Countable F] (v : InfinitePlace F)
    (compact : IsCompact {y : mellinClass F | mellinClassNorm (F:=F) y = 1})
    (ξ : Measure (AdeleRing (𝓞 F) F)ˣ) [ξ.IsHaarMeasure] (u : Set (AdeleRing (𝓞 F) F)ˣ)
    (hu : IsAddFundamentalDomain (Additive Fˣ) u ξ)

include v compact hu in
theorem tt_torus_integrable (f : TraceQuotient F → ℂ) (hf : Continuous f)
    (decay : ∃ D : ℝ, 0 ≤ D ∧ ∀ y : Y,
      let t := mellinClassNorm (F:=F) y
      ‖f (mellinPoint (F:=F) y)‖ * max t t⁻¹ ≤ D) :
    Integrable (fun y => f (mellinPoint (F:=F) y))
      ((ξ.restrict u).map (fun y : U => (y : Y))) := by
  obtain ⟨cover,meas,M,hM⟩ := mixed_mellin_bands v compact ξ
  obtain ⟨D,hd,h⟩ := decay
  refine kl_band_integrable _ _ (mixed_mellin_measurable f hf).aestronglyMeasurable
    mixedNormBand cover meas M D hd (hM u hu) ?_
  intro k y hy
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mixed_band_decay k y hy) hd)
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),
    abs_eq_max_neg,Real.exp_monotone.map_max,Real.exp_neg,
    Real.exp_log (mellinClassNorm_pos (F:=F) y)]
  exact h y

include v compact hu in
theorem tt_spectral_truncation
    (E : Finset (FinitePlace F)) (n : InfinitePlace F → ℕ) (hn : ∀ j, 3 ≤ n j)
    (I : Finset ι) (ρ A lam : ι → ℂ) (φ : ι → TraceQuotient F → ℂ)
    (K : TraceQuotient F → TraceQuotient F → ℂ)
    (hk : ∀ x y, K x y = ∑ i ∈ I, A i * lam i * (φ i x * conj (φ i y)))
    (hc : ∀ i ∈ I, Continuous (φ i))
    (decay : ∀ i ∈ I, ∃ D : ℝ, 0 ≤ D ∧ ∀ y : Y,
      let t := mellinClassNorm (F:=F) y
      ‖φ i (mellinPoint (F:=F) y)‖ * max t t⁻¹ ≤ D)
    (C : ι → ℂ) (hC : ∀ i ∈ I, conj (C i) = C i) :
    let dm := (ξ.restrict u).map (fun y : U => (y : Y))
    let l := fun j => (n j + 1) / 2
    let P := fun i y => φ i (mellinPoint (F:=F) y)
    (∀ i ∈ I, (∫ y, P i y ∂dm) = ρ i * (spectralGamma l : ℂ) * C i) →
    (∀ T, Integrable (spectralAxisTT K) ((dm.restrict (ttTorusWindow (F:=F) T)).prod dm) ∧
      (∫ z, spectralAxisTT K z ∂(dm.restrict (ttTorusWindow (F:=F) T)).prod dm) =
        spectralPair I A lam (fun i => ∫ y in ttTorusWindow (F:=F) T, P i y ∂dm)
          (fun i => ∫ y, P i y ∂dm)) ∧
    Tendsto (fun T => (∫ z, spectralAxisTT K z ∂(dm.restrict (ttTorusWindow (F:=F) T)).prod dm) /
      (↑(spectralDen E n * spectralGamma l ^ 2) : ℂ))
      atTop (𝓝 (spectralSum E n I ρ A (fun i => lam i * C i ^ 2))) := by
  intro dm l P hT
  obtain ⟨cover,_,M,hM⟩ := mixed_mellin_bands v compact ξ
  letI : SigmaFinite dm :=
    ⟨⟨⟨mixedNormBand,fun _ => trivial,fun k => (hM u hu k).trans_lt ENNReal.ofReal_lt_top,cover⟩⟩⟩
  have it : ∀ i ∈ I, Integrable (P i) dm :=
    fun i hi => tt_torus_integrable v compact ξ u hu (φ i) (hc i hi) (decay i hi)
  have hl : ∀ j, 0 < l j := by
    intro j
    have := hn j
    unfold l
    omega
  constructor
  · intro T
    exact spectralIntegral _ dm I A lam P P (spectralAxisTT K)
      (fun i hi => (it i hi).restrict) it (Eventually.of_forall fun z => hk _ _)
  obtain ⟨hint,heq⟩ := spectralAxes_TT E n hn I ρ A lam φ K hk l hl dm C it hT hC
  rw [← heq]
  exact (tt_torus_first_limit dm (spectralAxisTT K) hint).div_const _

end QuadraticTwists.Hilbert.Hecke
