import Manin.RelativeApplication
import Manin.RelativeFamily
import Manin.RelativeComplex
import Manin.RelativeMajorant

/-! Conclusion in (S). Use the same partial-sum estimate for both
the volume bound and every component of the complex test. -/
namespace Manin

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal ComplexConjugate

variable {ι X W G : Type*} {A N : Type} [Group A] [MeasurableSpace A]
    {Γ : Subgroup A} [Countable Γ] [MeasurableSingletonClass Γ] [MeasurableSpace N] {dn : Measure N} [SFinite dn] {Y : ι → Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
    [∀ v, TopologicalSpace (Y v)] [∀ v, CompactSpace (Y v)] [∀ v, T2Space (Y v)]
    [∀ v, MeasurableSpace (Y v)] [OpensMeasurableSpace (∀ v, Y v)]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (V : G → X → X) (Level : Subgroup G → Prop)
    {π : Measure X} [IsProbabilityMeasure π] [π.IsOpenPosMeasure]
    (m : ∀ v, Measure (Y v)) [∀ v, IsProbabilityMeasure (m v)]
    [∀ v, OpensMeasurableSpace (Y v)] [∀ v, (m v).IsOpenPosMeasure]
    {h : Γ × N → ℝ} {β b : ℝ≥0}
    {ω : Measure (∀ v, Y v)} {B : Set (∀ v, Y v)}
    {ν : Measure (Γ × N)} {dw : Measure W} {x : Γ × N → X}
    {y : Γ × N → ∀ v, Y v} {u : Γ × N → W} {l : Filter W}
    {Z H : ℕ → Type*}
    [∀ n, Group (Z n)] [∀ n, TopologicalSpace (Z n)]
    [∀ n, Group (H n)] [∀ n, TopologicalSpace (H n)] [∀ n, IsTopologicalGroup (H n)]
    [∀ n, CompactSpace (H n)] [∀ n, T2Space (H n)] [∀ n, SecondCountableTopology (H n)]
    (R : ∀ n, Z n → X → X) (q : ∀ n, Z n →* H n) {d : ℕ}
    [ProperSpace W] [IsFiniteMeasureOnCompacts dw]
    (ω₀ : ∀ v, Measure (Y v)) [∀ v, IsFiniteMeasure (ω₀ v)] (L : ι → Set (X → X))

theorem relative_limit
    (hm : ∀ v, m v = peyreProbability (ω₀ v))
    (hω : ω = b • Measure.infinitePi m)
    (hcl : IsClopen B) (hmem : ∀ g, y g ∈ B)
    (hν : ν = ((Measure.count : Measure Γ).prod dn).withDensity (fun z => ENNReal.ofReal (h z)))
    (hH : Measurable h) (hH₀ : ∀ z, 0 ≤ h z) (hu : Measurable u)
    (hx : Measurable x) (hy : Measurable y)
    (ht : ∀ (φ : (∀ v, Y v) → ℂ) (f : W → ℂ), Continuous φ → Continuous f →
      HasCompactSupport f → TorusPartial Γ dn (torusOriginal h u y φ f) l
        (((β : ℝ) : ℂ) * (∫ z in B, φ z ∂ω) * ∫ w, f w ∂dw))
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
        RelativeFamily ω₀ π x y (nilWindow (ν.restrict (y ⁻¹' Set.pi univ C)) u f) (R n)
          (fun z => conj (χ (q n z))) L b') :
    VolumeBoxBound ν u ∧
    ∀ (K : C(X,ℂ)) (φ : (∀ v, Y v) → ℂ) (ψ : W → ℂ), Continuous φ → Continuous ψ →
      HasCompactSupport ψ →
      (∀ t, Integrable (fun g => K (x g) * φ (y g) * ψ (u g - t)) ν) ∧
      Tendsto (fun t => ∫ g, K (x g) * φ (y g) * ψ (u g - t) ∂ν) l
        (𝓝 ((((β : ℝ) : ℂ) * (∫ w, K w ∂π) * (∫ w, ψ w ∂dw)) *
          ∫ z in B, φ z ∂ω)) := by
  constructor
  · apply relative_boxes hν hH hH₀ hu (l := l)
    intro f hc hk _
    have h' := ht (fun _ => 1) (fun w => (f w : ℂ)) continuous_const
      (Complex.continuous_ofReal.comp hc) (hk.comp_left (g := Complex.ofReal) (by simp))
    have he : torusOriginal h u y (fun _ => 1) (fun w => (f w : ℂ)) =
        (fun t z => (h z : ℂ) * (f (u z - t) : ℂ)) := by
      funext t z
      simp [torusOriginal]
    rw [he] at h'
    exact ⟨_,h'⟩
  intro K φ ψ hφ hψ hs
  let Φ : C((∀ v, Y v),ℂ) := ⟨φ,hφ⟩
  have hb (g) : ‖K (x g) * φ (y g)‖ ≤ ‖K‖ * ‖Φ‖ := by
    rw [norm_mul]
    exact mul_le_mul (K.norm_coe_le_norm _) (Φ.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  refine relative_complex hu ((K.continuous.measurable.comp hx).mul (hφ.measurable.comp hy))
    hb hψ hs ?_
  intro f hc hk hn
  have ht' := fun φ hφ => ht φ (fun w => (f w : ℂ)) hφ (Complex.continuous_ofReal.comp hc)
    (hk.comp_left (g := Complex.ofReal) (by simp))
  have hf := (relative_window hν hH hH₀ hu hy hc hn ht').1
  refine ⟨hf,relative_application V Level m R q hω hcl hmem hν hH hH₀ hu hc hx hy hn ht'
    htrans hlast hR hlev hact ?_ K.continuous hφ⟩
  intro S C hC hS hB n hn' F hF
  have hmeas := relative_rectangle_measurable S C (fun v => (hC v).1.isClosed.measurableSet) hS
  letI : ∀ t, IsFiniteMeasure (nilWindow (ν.restrict (y ⁻¹' Set.pi univ C)) u f t) :=
    fun t => relative_indicator_finite (hy hmeas) u f t (hf t)
  exact relative_central_phase m ω₀ hm hS hL hF (hdata f hc hk hn S C hC hS hB n hn')

end Manin
