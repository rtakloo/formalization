import Manin.BigStageTests
import Manin.StageActions

/-! Proposition 11.2. Apply Proposition 6.1 to the normalized fiber
balls and specialize its second test to any one local coordinate.
The compact quotient variable and the local test are independent in
the limit. -/

namespace Manin

open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction

variable {ι X D : Type*} {Y : ι → Type*}
    [∀ v, MeasurableSpace (Y v)] (m : ∀ v, Measure (Y v))
    [∀ v, IsProbabilityMeasure (m v)]

theorem big_coordinate_integral (v : ι) {f : Y v → ℝ} (hf : Measurable f) :
    (∫ z, f (z v) ∂Measure.infinitePi m) = ∫ z, f z ∂m v := by
  classical
  have he : (Measure.infinitePi m).map (fun z => z v) = m v := by
    ext S hs
    rw [Measure.map_apply (measurable_pi_apply v) hs]
    let A : ∀ i, Set (Y i) := Function.update (fun _ => ∅) v S
    have hv : A v = S := Function.update_self _ _ _
    have hm : ∀ i ∈ ({v} : Finset ι), MeasurableSet (A i) := by
      intro i hi
      rw [Finset.mem_singleton.mp hi,hv]
      exact hs
    simpa [Set.pi_def,hv] using Measure.infinitePi_pi m hm
  have h := integral_map (μ := Measure.infinitePi m)
    (measurable_pi_apply v).aemeasurable hf.aestronglyMeasurable
  rw [he] at h
  exact h.symm

variable [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace D]
    [∀ v, TopologicalSpace (Y v)]

def BigLocalMean (dg : Measure D) (π : Measure X) (x : D → X) (y : D → (∀ v, Y v))
    (H : D → ℝ) : Prop :=
  ∀ (v : ι) (f : Y v → ℝ), Continuous f → ∀ F : X → ℝ, Continuous F →
    Tendsto (fun B : ℝ => ∫ g, F (x g) * f (y g v) ∂ProbabilityTheory.cond dg {g | H g ≤ B})
      atTop (𝓝 ((∫ z, F z ∂π) * ∫ z, f z ∂m v))

variable [CompactSpace X] [BorelSpace X] [∀ v, CompactSpace (Y v)]
    [∀ v, T2Space (Y v)] [∀ v, OpensMeasurableSpace (Y v)]
    [OpensMeasurableSpace (∀ v, Y v)]
    {dg : Measure D} {π : Measure X} [IsProbabilityMeasure π] [π.IsOpenPosMeasure]
    {x : D → X} {y : D → (∀ v, Y v)} {H : D → ℝ}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (V : G → X → X) (Level : Subgroup G → Prop)
    {Z T : ℕ → Type*} [∀ n, Group (Z n)] [∀ n, TopologicalSpace (Z n)]
    [∀ n, Group (T n)] [∀ n, TopologicalSpace (T n)] [∀ n, IsTopologicalGroup (T n)]
    [∀ n, CompactSpace (T n)] [∀ n, T2Space (T n)] [∀ n, SecondCountableTopology (T n)]
    (R : ∀ n, Z n → X → X) (q : ∀ n, Z n →* T n) {d : ℕ}
    (hx : Measurable x) (hy : Measurable y)
    (htrans : ∀ w z, ∃ g, R 0 g w = z) (hlast : ∀ g w, R d g w = w)
    (hR : ∀ n < d, ∀ g, MeasurePreserving (R n g) π π)
    (hlev : LevelAction V Level)
    (hact : ∀ n < d, CentralAction V (R n) (R (n+1)) (q n))
    (hph : ∀ n < d, ∀ K ∈ centralGenerators (R n) (R (n+1)) V Level (q n),
      PhaseSlices m π x y (fun B : ℝ => ProbabilityTheory.cond dg {g | H g ≤ B}) (R n) K)

include hx hy htrans hlast hR hlev hact hph

theorem big_mean_of_stages
    (hs : ScalarStageTests m y (fun B : ℝ => ProbabilityTheory.cond dg {g | H g ≤ B}) atTop 1) :
    BigLocalMean m dg π x y H := by
  intro v f hf F hF
  have ht := averaging_of_centralActions V Level m R q hx hy zero_le_one hs
    htrans hlast hR hlev hact hph
    (K := fun w => (F w : ℂ)) (h := fun z => (f (z v) : ℂ))
    (Complex.continuous_ofReal.comp hF)
    (Complex.continuous_ofReal.comp (hf.comp (continuous_apply v)))
  have hlim : Tendsto (fun B : ℝ =>
      ((∫ g, F (x g) * f (y g v) ∂ProbabilityTheory.cond dg {g | H g ≤ B} : ℝ) : ℂ))
      atTop (𝓝 ((((∫ z, F z ∂π) * ∫ z, f z ∂m v) : ℝ) : ℂ)) := by
    simpa only [Complex.ofReal_one,one_mul,← Complex.ofReal_mul,integral_complex_ofReal,
      big_coordinate_integral m v hf.measurable] using ht
  simpa only [Function.comp_def,Complex.ofReal_re] using
    (Complex.continuous_re.tendsto _).comp hlim

theorem big_mean_of_balls
    (ht : ∀ (s : Finset ι) (f : ∀ v, Y v →ᵇ ℝ), (∀ v ∈ s, ∀ z, 0 ≤ f v z) →
      Tendsto (fun B : ℝ => (∫ g in {g | H g ≤ B}, ∏ v ∈ s, f v (y g v) ∂dg) /
        dg.real {g | H g ≤ B}) atTop (𝓝 (∏ v ∈ s, ∫ z, f v z ∂m v))) :
    BigLocalMean m dg π x y H :=
  big_mean_of_stages m V Level R q hx hy htrans hlast hR hlev hact hph
    (big_scalar_stage_of_balls (μ := dg) (W := fun B : ℝ => {g | H g ≤ B}) m hy ht)

end Manin
