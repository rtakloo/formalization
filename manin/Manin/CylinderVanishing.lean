import Manin.CylinderMoment
import Manin.SliceVanishing

/-! Proposition 6.1, Steps 2 and 3. The same finite partition is used
for all measures, with the product coordinates held fixed in each
application of the induction hypothesis. -/

namespace Manin
open MeasureTheory Filter Topology
open scoped Classical

variable {ι E : Type*} [SeminormedAddCommGroup E] {Y : ι → Type*}
    [∀ v, MeasurableSpace (Y v)] (m : ∀ v, Measure (Y v)) [∀ v, IsProbabilityMeasure (m v)]
    {Ω : ∀ v, Set (Y v)} {ρ : ℝ} {B bad : Finset ι}
    {φ : (∀ v, Y v) → ℂ} {A : ∀ v, Y v → E → E} {P : Finset ι → E → Prop} {Φ : E}
    {J D X : Type*} [MeasurableSpace D] [MeasurableSpace X]
    {ν : J → Measure D} [∀ i, IsFiniteMeasure (ν i)]
    {l : Filter J} {c : ℝ} {z : J → ℂ}
    {π : Measure X} {x : D → X} {y : D → (∀ v, Y v)}

/-- The functions on the cylinders are continuous representatives in
the intended application. Evaluation on an equivalence class in L²
would not determine their values on the sampled points. -/
def CylinderInduction (π : Measure X) (x : D → X) (y : D → (∀ v, Y v))
    (φ : (∀ v, Y v) → ℂ) (ν : J → Measure D) (l : Filter J) (c : ℝ) (z : J → ℂ)
    (b : (∀ v, Y v) → ℝ) : Prop :=
  ∃ (n : ℕ) (U : Fin n → Set (∀ v, Y v)) (G : Fin n → X → ℂ) (F : D → ℂ),
    (∀ a, ∃! j, a ∈ U j) ∧ (∀ j, MeasurableSet (U j)) ∧
    (∀ d j, y d ∈ U j → F d = G j (x d) * φ (y d)) ∧
    (∀ a j, a ∈ U j → b a = ∫ w, ‖G j w‖ ^ 2 ∂π) ∧
    (∀ i, Integrable F (ν i)) ∧ (∀ i, Integrable (fun d => ‖F d‖ ^ 2) (ν i)) ∧
    (∀ i, z i = ∫ d, F d ∂ν i) ∧
    (∀ᶠ i in l, ∀ j, Integrable (fun d =>
      ‖G j (x d)‖ ^ 2 * (U j).indicator (fun a => ‖φ a‖ ^ 2) (y d)) (ν i)) ∧
    (∀ j, Tendsto (fun i => ∫ d, ‖G j (x d)‖ ^ 2 *
      (U j).indicator (fun a => ‖φ a‖ ^ 2) (y d) ∂ν i) l
      (𝓝 (c * (∫ w, ‖G j w‖ ^ 2 ∂π) * (∫ a in U j, ‖φ a‖ ^ 2 ∂Measure.infinitePi m))))

theorem slice_vanishing_of_cylinders
    (hc : Tendsto (fun i => (ν i).real Set.univ) l (𝓝 c)) (hc₀ : 0 ≤ c)
    {f : (∀ v : B, Y v) → ℝ} (hf : Measurable f) (hf₀ : ∀ a, 0 ≤ f a)
    (hφ : ∀ a, ‖φ a‖ ^ 2 = f (B.restrict a))
    (hi : Integrable (fun a => ‖φ a‖ ^ 2) (Measure.infinitePi m))
    (hΩ : ∀ v, MeasurableSet (Ω v)) (hdiv : ¬ Summable (fun v => (m v).real (Ω v)))
    (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hΦ : P ∅ Φ)
    (hstep : ∀ v ∉ bad, ∀ S : Finset ι, v ∉ S → ∀ w, P S w → ∀ a : Y v,
      P (insert v S) (A v a w) ∧
      (a ∈ Ω v → ‖A v a w‖ ≤ ρ * ‖w‖) ∧ (a ∉ Ω v → ‖A v a w‖ ≤ ‖w‖))
    (ht : ∀ L : List ι, L.Nodup → Disjoint L.toFinset (B ∪ bad) →
      CylinderInduction m π x y φ ν l c z (fun a => ‖sliceProduct A L a Φ‖ ^ 2)) :
    Tendsto z l (𝓝 0) := by
  refine slice_vanishing m hc hc₀ hf hf₀ (by simpa only [hφ] using hi) hΩ hdiv
    hρ hρ₁ hΦ hstep ?_
  intro L hL hdis
  obtain ⟨n,U,G,F,hpart,hm,hF,hb,h₁,h₂,hz,hint,hlim⟩ := ht L hL hdis
  refine ⟨F,h₁,h₂,hz,?_⟩
  simpa only [hφ] using tendsto_cylinder_moment hpart hm hF hb hi hint hlim

end Manin
