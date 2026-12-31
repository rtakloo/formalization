import Manin.RelativeScalar
import Manin.StageActions

/-! Conclusion in (S). Apply Proposition 6.1 to the inverse-height measure
restricted by one clopen rectangle. Retain its actual mass in the limit. -/
namespace Manin

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal

variable {ι X D W G : Type*} {Y : ι → Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace D] [NormedAddCommGroup W] [MeasurableSpace W]
    [∀ v, TopologicalSpace (Y v)] [∀ v, CompactSpace (Y v)] [∀ v, T2Space (Y v)]
    [∀ v, MeasurableSpace (Y v)] [OpensMeasurableSpace (∀ v, Y v)]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (V : G → X → X) (Level : Subgroup G → Prop)
    {π : Measure X} [IsProbabilityMeasure π] [π.IsOpenPosMeasure]
    (m : ∀ v, Measure (Y v)) [∀ v, IsProbabilityMeasure (m v)]
    (S : Finset ι) (C : ∀ v, Set (Y v)) {β b : ℝ≥0}
    {ω : Measure (∀ v, Y v)} {B : Set (∀ v, Y v)}
    {ν : Measure D} {dw : Measure W} {x : D → X}
    {y : D → ∀ v, Y v} {u : D → W} {ψ : W → ℝ} {l : Filter W}
    {Z H : ℕ → Type*}
    [∀ n, Group (Z n)] [∀ n, TopologicalSpace (Z n)]
    [∀ n, Group (H n)] [∀ n, TopologicalSpace (H n)] [∀ n, IsTopologicalGroup (H n)]
    [∀ n, CompactSpace (H n)] [∀ n, T2Space (H n)] [∀ n, SecondCountableTopology (H n)]
    (R : ∀ n, Z n → X → X) (q : ∀ n, Z n →* H n) {d : ℕ}

theorem relative_average
    (hω : ω = b • Measure.infinitePi m) (hB : Set.pi univ C ⊆ B)
    (hC : ∀ v, MeasurableSet (C v)) (hS : ∀ v ∉ S, C v = univ)
    (hpos : ∀ v, 0 < m v (C v)) (hcl : IsClopen (Set.pi univ C))
    (hx : Measurable x) (hy : Measurable y) (hn : ∀ w, 0 ≤ ψ w)
    (hfin : ∀ t, IsFiniteMeasure (nilWindow ν u ψ t))
    (hv : ∀ φ : (∀ v, Y v) → ℂ, Continuous φ →
      Tendsto (fun t => ∫ g, φ (y g) ∂nilWindow ν u ψ t) l
        (𝓝 ((∫ z, φ z ∂(β • ω.restrict B)) * ((∫ w, ψ w ∂dw : ℝ) : ℂ))))
    (htrans : ∀ w z, ∃ g, R 0 g w = z) (hlast : ∀ g w, R d g w = w)
    (hR : ∀ n < d, ∀ g, MeasurePreserving (R n g) π π)
    (hlev : LevelAction V Level)
    (hact : ∀ n < d, CentralAction V (R n) (R (n+1)) (q n))
    (hph : ∀ n < d, ∀ K ∈ centralGenerators (R n) (R (n+1)) V Level (q n),
      PhaseSlices (fun v => ProbabilityTheory.cond (m v) (C v)) π x y
        (nilWindow (ν.restrict (y ⁻¹' Set.pi univ C)) u ψ) (R n) K)
    {K : X → ℂ} {φ : (∀ v, Y v) → ℂ} (hK : Continuous K) (hφ : Continuous φ) :
    Tendsto (fun t => ∫ g, K (x g) * φ (y g) ∂(nilWindow ν u ψ t).restrict (y ⁻¹' Set.pi univ C)) l
      (𝓝 ((((β : ℝ) : ℂ) * (∫ w, K w ∂π) * ((∫ w, ψ w ∂dw : ℝ) : ℂ)) *
        ∫ z in Set.pi univ C, φ z ∂ω)) := by
  letI : ∀ v, IsProbabilityMeasure (ProbabilityTheory.cond (m v) (C v)) :=
    fun v => ProbabilityTheory.cond_isProbabilityMeasure (hpos v).ne'
  have hm := hy hcl.isClosed.measurableSet
  letI : ∀ t, IsFiniteMeasure (nilWindow (ν.restrict (y ⁻¹' Set.pi univ C)) u ψ t) :=
    fun t => relative_indicator_finite hm u ψ t (hfin t)
  obtain ⟨h₀,hsc⟩ := relative_scalar m S C hω hB hC hS hpos hcl hy hn hv
  have h := averaging_of_centralActions V Level
    (fun v => ProbabilityTheory.cond (m v) (C v)) R q hx hy h₀ hsc
    htrans hlast hR hlev hact hph hK hφ
  have hval := congrArg (fun μ => ∫ z, φ z ∂μ)
    (relative_rectangle_scale (β := β) m S C hω hB hC hS hpos)
  dsimp only at hval
  rw [Measure.restrict_smul,Measure.restrict_restrict_of_subset hB,
    integral_smul_nnreal_measure,integral_smul_nnreal_measure,NNReal.smul_def,
    NNReal.smul_def,Complex.real_smul,Complex.real_smul] at hval
  simp only [relative_indicator_window hm] at h
  have he : (((β : ℝ) : ℂ) * (∫ w, K w ∂π) * ((∫ w, ψ w ∂dw : ℝ) : ℂ)) *
      (∫ z in Set.pi univ C, φ z ∂ω) =
      (((β : ℝ) * ω.real (Set.pi univ C) * (∫ w, ψ w ∂dw) : ℝ) : ℂ) *
        (∫ w, K w ∂π) *
          (∫ a, φ a ∂Measure.infinitePi (fun v => ProbabilityTheory.cond (m v) (C v))) := by
    change ((β : ℝ) : ℂ) * (∫ z in Set.pi univ C, φ z ∂ω) =
      (((β : ℝ) * ω.real (Set.pi univ C) : ℝ) : ℂ) *
        (∫ a, φ a ∂Measure.infinitePi (fun v => ProbabilityTheory.cond (m v) (C v))) at hval
    rw [mul_right_comm, mul_right_comm ((β : ℝ) : ℂ)]
    rw [hval]
    simp only [Complex.ofReal_mul]
    ring
  rw [he]
  exact h

end Manin
