import Manin.BigPlaces
import Manin.BigVolumeLaw
import Manin.FullResidue
import Manin.RayGRS

/-! Proposition 11.1. Separate the ordinary field inputs from the
geometric hypotheses, allowing the exceptional set to depend on the
finite observation. No narrow class estimate is required in degree one. -/
namespace Manin
open MeasureTheory Set IsDedekindDomain Filter Topology
open scoped NumberField nonZeroDivisors

variable {K A : Type} [Field K] [NumberField K] [Fintype A]
    {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    {ℓ κ : J → ℝ} (F : ↥(bigCritical ℓ κ) → Type)
    [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]

theorem big_ordinary_class {E : Type} [Field E] [NumberField E] {α : ℝ}
    (q : (Ideal (𝓞 E))⁰)
    (hz : 2 ≤ Module.finrank ℚ E → OrdinaryZetaPole E α)
    (hc : 2 ≤ Module.finrank ℚ E → GRSEstimate q α) :
    OrdinaryClassInput q :=
  fun hd => ⟨α,ordinary_zeta_residue_limit (hz hd),hc hd⟩

theorem big_residue_pos {E : Type} [Field E] [NumberField E] {α : ℝ}
    (hz : 2 ≤ Module.finrank ℚ E → OrdinaryZetaPole E α) :
    0 < fullZetaResidue E := by
  have hp : 0 < Module.finrank ℚ E := Module.finrank_pos
  by_cases hd : Module.finrank ℚ E = 1
  · rw [narrowOne_residue hd]; exact zero_lt_one
  · have h := hz (by omega)
    rw [ordinary_zeta_residue h]
    exact h.1

variable {X : NilPlace K A → Type} [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)]
    [∀ i, IsTopologicalGroup (X i)] [∀ i, SecondCountableTopology (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] [∀ i, LocallyCompactSpace (X i)]
    [∀ i, T2Space (X i)] {D : Type*} [MeasurableSpace D]

structure BigPlaceData (ℓ κ : J → ℝ) (F : ↥(bigCritical ℓ κ) → Type)
    [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    (dx μ : ∀ i, Measure (X i)) (u : ∀ i, X i → J → ℝ)
    (dg : Measure D) (w : D → J → ℝ) (H : D → ℝ) (r : ∀ i, D → X i) : Prop where
  pos : ∀ g, 0 < H g
  meas : Measurable H
  vector : Measurable w
  lower : ∀ j, ∃ a : ℝ, ∀ g, a ≤ w g j
  height : ∀ g, Real.log (H g) = ∑ j, ℓ j * w g j
  localMeas : ∀ i, Measurable (u i)
  coord : ∀ i, Measurable (r i)
  localLaw : ∀ i, BigExceptionalLaw ℓ κ (dx i) (u i)
  tilt : ∀ i, μ i = bigBaseWeight ℓ κ (dx i) (u i)
  places : ∀ T : Finset (HeightOneSpectrum (𝓞 K)),
    ∃ (S : Finset (HeightOneSpectrum (𝓞 K))) (V : ℕ → HeightOneSpectrum (𝓞 K))
      (hcov : ∀ v, v ∉ S ↔ ∃ n, V n = v), T ⊆ S ∧ Function.Injective V ∧
      BigPlacePresentation dx u dg w r S V ∧ BigPlaceEstimate ℓ κ F μ u hcov

variable {dx μ : ∀ i, Measure (X i)} [∀ i, (dx i).IsMulLeftInvariant]
    [∀ i, SigmaFinite (dx i)] {u : ∀ i, X i → J → ℝ}
    {dg : Measure D} {w : D → J → ℝ} {H : D → ℝ} {r : ∀ i, D → X i}
    {α : ↥(bigCritical ℓ κ) → ℝ}
    (hz : ∀ j, 2 ≤ Module.finrank ℚ (F j) → OrdinaryZetaPole (F j) (α j))
    (hc : ∀ j, 2 ≤ Module.finrank ℚ (F j) → ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      GRSEstimate (primeModulus (F j) S) (α j))
    (d : BigPlaceData ℓ κ F dx μ u dg w H r)

omit [∀ i, IsTopologicalGroup (X i)] [∀ i, SecondCountableTopology (X i)]
    [∀ i, BorelSpace (X i)] [∀ i, LocallyCompactSpace (X i)] [∀ i, T2Space (X i)]
    [∀ i, (dx i).IsMulLeftInvariant] [∀ i, SigmaFinite (dx i)] in
include d in
theorem big_arithmetic_lower (hℓ : ∀ j, 0 < ℓ j) :
    ∃ m : ℝ, 0 < m ∧ ∀ g, m ≤ H g := by
  choose a ha using d.lower
  refine ⟨Real.exp (∑ j, ℓ j * a j),Real.exp_pos _,fun g => ?_⟩
  rw [← Real.exp_log (d.pos g),Real.exp_le_exp,d.height]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ha j g) (hℓ j).le

include hz hc d

omit [∀ i, IsTopologicalGroup (X i)] [∀ i, SecondCountableTopology (X i)]
    [∀ i, BorelSpace (X i)] [∀ i, LocallyCompactSpace (X i)] [∀ i, T2Space (X i)]
    [∀ i, (dx i).IsMulLeftInvariant] [∀ i, SigmaFinite (dx i)] in
theorem big_arithmetic_blocks (t : Finset (NilPlace K A)) :
    BigRawBlock ℓ κ F K A (fun j => fullZetaResidue (F j)) (fun j => bigPlaceZeta (F j))
      dx μ u dg w r t := by
  refine big_places_of_cofinal ℓ κ F ?_ t
  intro T
  obtain ⟨S,V,hcov,ht,hV,hg,he⟩ := d.places T
  exact ⟨S,V,hcov,ht,hV,fun j => big_ordinary_class _ (hz j) (fun hd => hc j hd S),hg,he⟩

theorem big_arithmetic_volume (hℓ : ∀ j, 0 < ℓ j) (hκ : ∀ j, 0 < κ j) :
    BigAngularInput ℓ κ (fun j => fullZetaResidue (F j)) (fun j => bigPlaceZeta (F j))
      (fun i => (μ i).real univ) dg H ∧
    ∀ s : Finset (NilPlace K A), Tendsto (fun B : ℝ =>
      bigWeakMeasure ((ProbabilityTheory.cond dg {g | H g ≤ B}).map (fun g (v : s) => r v g)))
      atTop (𝓝 (bigWeakMeasure (Measure.pi (fun v : s => ProbabilityTheory.cond (μ v) univ)))) := by
  have h := big_volume_law hℓ hκ (fun j => big_residue_pos (hz j))
    (fun j => big_place_zeta_pos (F j)) d.pos d.meas d.vector d.lower d.height d.localMeas
    d.coord d.localLaw d.tilt (big_arithmetic_blocks F hz hc d)
  exact ⟨(h ∅).1,fun s => (h s).2.2.2.2.2⟩

end Manin
