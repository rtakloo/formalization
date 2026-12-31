import Mathlib.Topology.Metrizable.Urysohn
import Manin.BigRawBlock
import Manin.BigExceptional
import Manin.BigWeakVolume

/-! Proposition 11.1. Use a single family of inverse-height weighted
measures as the finite support varies. The global space may represent
the full group or an individual fiber. -/
namespace Manin
open MeasureTheory Filter Topology Set Asymptotics
open scoped NumberField BoundedContinuousFunction

variable {K : Type} [Field K] [NumberField K] {A Ω : Type} [Fintype A]
    {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    {ℓ κ : J → ℝ} {F : ↥(bigCritical ℓ κ) → Type} [∀ j, Field (F j)]
    [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    {X : Ω → Type} [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)]
    [∀ i, IsTopologicalGroup (X i)] [∀ i, SecondCountableTopology (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] [∀ i, LocallyCompactSpace (X i)] [∀ i, T2Space (X i)]
    {Y : Type*} [MeasurableSpace Y]
    {ρ : ↥(bigCritical ℓ κ) → ℝ} {ζ : ↥(bigCritical ℓ κ) → Ω → ℝ}
    {dx μ : ∀ i, Measure (X i)} [∀ i, (dx i).IsMulLeftInvariant] [∀ i, SigmaFinite (dx i)]
    {u : ∀ i, X i → J → ℝ} {dy : Measure Y} {w : Y → J → ℝ}
    {H : Y → ℝ} {π : ∀ i, Y → X i}

theorem big_volume_law (hℓ : ∀ j, 0 < ℓ j) (hκ : ∀ j, 0 < κ j)
    (hρ : ∀ j, 0 < ρ j) (hζ : ∀ j i, 0 < ζ j i)
    (hH : ∀ y, 0 < H y) (hm : Measurable H)
    (hw : Measurable w) (hr : ∀ j, ∃ r : ℝ, ∀ g, r ≤ w g j)
    (hh : ∀ g, Real.log (H g) = ∑ j, ℓ j * w g j)
    (hu : ∀ i, Measurable (u i)) (hπ : ∀ i, Measurable (π i))
    (hloc : ∀ i, BigExceptionalLaw ℓ κ (dx i) (u i))
    (hμ : ∀ i, μ i = bigBaseWeight ℓ κ (dx i) (u i))
    (d : ∀ t, BigRawBlock ℓ κ F K A ρ ζ dx μ u dy w π t)
    (s : Finset Ω) :
    let I := fun i => (μ i).real univ
    let p := fun y (i : s) => π i y
    BigAngularInput ℓ κ ρ ζ I dy H ∧
    (∀ B : ℝ, dy {y | H y ≤ B} < ⊤) ∧ 0 < bigCoefficient ℓ κ ρ ζ I ∧
    (fun B : ℝ => dy.real {y | H y ≤ B}) ~[atTop]
      (fun B => bigCoefficient ℓ κ ρ ζ I * bigScale (bigA ℓ κ) (bigB ℓ κ) B) ∧
    (∀ᶠ B : ℝ in atTop, IsProbabilityMeasure ((ProbabilityTheory.cond dy {y | H y ≤ B}).map p)) ∧
    Tendsto (fun B : ℝ => bigWeakMeasure ((ProbabilityTheory.cond dy {y | H y ≤ B}).map p)) atTop
      (𝓝 (bigWeakMeasure (Measure.pi (fun i : s => ProbabilityTheory.cond (μ i) univ)))) := by
  intro I p
  letI : ∀ i, IsFiniteMeasure (μ i) := fun i => by rw [hμ]; exact (hloc i).finite
  have hpos (i) : 0 < (μ i).real univ := by
    rw [hμ,big_base_weight_mass ℓ κ (dx i) (hu i)]
    exact (hloc i).positive
  have hb (t : Finset Ω) (f : ∀ i, X i →ᵇ ℝ) :=
    big_raw_block hℓ hH hm hw hr hh hu hπ (fun i => (hloc i).integrable) hμ hpos t f (d t)
  have h := (hb ∅ (fun _ => 1)).1
  have hweak := big_weak_volume hℓ hκ hρ hζ h π hπ μ (fun _ => rfl)
    (fun t f _ => (hb t f).2) s
  obtain ⟨M,hM,hs⟩ := h.slab
  have hv := h.angular
  rw [← big_critical_card] at hs hv
  have he : bigSliceMass ℓ κ =
      1 / ((Nat.factorial (Fintype.card ↥(bigCritical ℓ κ) - 1) : ℝ) * ∏ j, bigWeights ℓ κ j) := by
    rw [big_critical_card]; rfl
  obtain ⟨hf,hc,_,heq⟩ := big_volume_asymptotic h.pos h.meas (bigA_pos hℓ hκ)
    (fun j => show 0 < bigWeights ℓ κ j from hℓ j) hρ h.integral hζ h.summable he hM hs hv
  rw [big_critical_card] at heq
  exact ⟨h,hf,hc,heq,hweak⟩

end Manin
