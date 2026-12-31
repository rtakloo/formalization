import Manin.BigShift
import Manin.BigRational

/-! Proposition 11.2. Recover rational point counts and local test
limits from periodized volume limits on one fixed fiber. Metric ratios
are evaluated on the ambient compact space Y. The local test and the
closed exceptional subset live on the compact local model X. -/

namespace Manin

open MeasureTheory Filter Topology Set

variable {K X Y : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K] [MeasurableMul K]
    [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X]
    (dg : Measure K) [dg.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts dg] [dg.IsOpenPosMeasure]
    (P : Measure X) [IsProbabilityMeasure P]
    {Γ : Subgroup K} {H : K → ℝ} {orbit : K → Y} {W : ℝ → Finset Γ}
    {ξ : K → X} {act : K × X → X} {a L : ℝ} {b : ℕ} {V : ℝ → ℝ}
    (hH : ∀ g, 0 < H g)
    (hr : LocalMetricRatios (fun g (_ : Unit) => Real.log (H g)) (fun g _ => orbit g))
    (ha : Continuous act) (he : ∀ g k, ξ (g*k) = act (k,ξ g))
    (hw : ∀ B γ, γ ∈ W B ↔ H γ ≤ B)
    (hL : 0 < L) (hV : Tendsto (fun B => V B / bigScale a b B) atTop (𝓝 L))
    (hp : ∀ f : X → ℝ, Continuous f → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      BigPeriodLimit dg Γ H V (fun g => f (ξ g)) (∫ x, f x ∂P))

include hH hr ha he hw hL hV hp

theorem big_fixed_test {f : X → ℝ} (hf : Continuous f) (hb : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun B => (∑ γ ∈ W B, f (ξ γ)) / V B) atTop (𝓝 (∫ x, f x ∂P)) := by
  have hone : BigPeriodLimit dg Γ H V (fun _ => 1) 1 := by
    simpa only [integral_const,measureReal_univ_eq_one,one_smul] using
      hp (fun _ => 1) continuous_const (fun _ => ⟨zero_le_one,le_rfl⟩)
  obtain ⟨A,hA⟩ := big_shift_windows (Γ := Γ) (W := W) hH hr hw
  refine big_rational_test (Γ := Γ) (A := A) (W := W) (F := fun g => f (ξ g))
    dg (big_height_continuous hH hr).measurable hA hw
    (hf.comp (big_local_continuous ha he)) (fun g => hb (ξ g)) hL hV ?_ ?_ (hp f hf hb) hone
  · intro ε hε
    filter_upwards [big_shift_distortion hH hr ε hε] with k hk γ
    exact hk γ
  · intro ε hε
    filter_upwards [big_local_variation ha he hf ε hε] with k hk γ
    exact hk γ

theorem big_fixed_count :
    Tendsto (fun B => ((W B).card : ℝ) / V B) atTop (𝓝 1) := by
  simpa using big_fixed_test dg P hH hr ha he hw hL hV hp
    (continuous_const (y := (1 : ℝ))) (fun _ => ⟨zero_le_one,le_rfl⟩)

theorem big_fixed_remove [T2Space X] [OpensMeasurableSpace X] [Measure.OuterRegular P]
    {Z : Set X} (hZ : IsClosed Z) (hz : P Z = 0)
    (keep : Γ → Prop) [DecidablePred keep] (hd : ∀ γ : Γ, ¬ keep γ → ξ γ ∈ Z) :
    Tendsto (fun B => (((W B).filter keep).card : ℝ) / V B) atTop (𝓝 1) := by
  exact big_remove P hZ hz (fun γ : Γ => ξ γ) keep hd W (big_volume_eventually_pos hL hV)
    (fun _ hf hb => big_fixed_test dg P hH hr ha he hw hL hV hp hf hb)

end Manin
