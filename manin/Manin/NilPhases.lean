import Manin.SliceDivergence
import Manin.SliceInactive
import Manin.NilScalar

/-! Corollary 6.4. Supply the phase data from the chosen active
places. All the other places are retained with identity operators. -/
namespace Manin
open MeasureTheory Filter Asymptotics
open scoped Classical

variable {ι X Z W : Type*} {D : Type} {Y : ι → Type*}
    [∀ v, TopologicalSpace (Y v)] [∀ v, MeasurableSpace (Y v)]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace D] {π : Measure X} [IsProbabilityMeasure π]
    {x : D → X} {y : D → (∀ v, Y v)} {ν : Measure D}
    {R : Z → X → X} {χ : Z → ℂ} {L : ι → Set (X → X)}
    {bad : Finset ι} {Ω : ∀ v, Set (Y v)} {ρ : ℝ} {K : C(X,ℂ)}
    [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W] {u : D → W}
    {ψ : W → ℝ} {P : Set ι} {Q : Set ℕ} {q N ω : ι → ℝ} {d : ℕ}

theorem nil_phases_of_split (m : ∀ v, Measure (Y v)) [∀ v, IsProbabilityMeasure (m v)]
    (hb : VolumeBoxBound ν u) (hu : Measurable u)
    (hc : Continuous ψ) (hk : HasCompactSupport ψ)
    (hm : ∀ v, MeasurableSet (Ω v)) (hoff : ∀ v ∉ P, Ω v = ∅)
    (hd : 1 ≤ d) (hdiv : ¬ Summable (fun p : Q => (p.val : ℝ)⁻¹))
    (hplace : ∀ᶠ p : Q in cofinite, ∃ v : P, q v = (p.val : ℝ))
    (hq : Tendsto (fun v : P => q v) cofinite atTop)
    (hω : (fun v : P => ω v - 1) =O[cofinite] (fun v : P => (q v)⁻¹))
    (hN : (fun v : P => N v - q v ^ (d - 1)) =O[cofinite]
      (fun v : P => q v ^ (d - 1) * Real.sqrt (q v)⁻¹))
    (hpart : ∀ᶠ v : P in cofinite, ∃ S ⊆ Ω v, (m v).real S =
      N v * (q v - 1) / (q v ^ (d + 1) * ω v))
    (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hχ : ∀ g, ‖χ g‖ = 1) (hne : ∃ g, χ g ≠ 1)
    (hK : ∀ z w, K (R z w) = χ z * K w) (hl : ∀ i ∉ bad, sliceLevel L i K)
    (hs : ∀ v ∈ P, v ∉ bad →
      SliceAt π x y (nilWindow ν u ψ) R χ L bad ρ v (Ω v)) :
    PhaseSlices m π x y (nilWindow ν u ψ) R K := by
  letI : ∀ t, IsFiniteMeasure (nilWindow ν u ψ t) := nil_window_finite hb hu hc hk
  have hdv := slice_divergence_of_split_contact m Ω hd
    (split_norm_reciprocals_not_summable hdiv hplace) hq hω hN hpart
  refine phaseSlices_of_local m hm hdv hρ hρ₁ hχ hne hK hl ?_
  intro v hv
  by_cases h : v ∈ P
  · exact hs v h hv
  · rw [hoff v h]
    exact sliceAt_empty v

end Manin
