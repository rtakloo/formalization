import Manin.StageMeasure
import Manin.RestrictedSpace
import Manin.Marginal

/-! §3, Lemma 3.3. Construct the restricted product using the original
local measures. The measure is independent of the shifts and phases. -/

namespace Manin

open MeasureTheory Filter
open scoped ENNReal

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsFiniteMeasure (μ i)]
    {S : ∀ i, Set (X i)} (hp : ∀ i, μ i (S i) ≠ 0)
    (hS : ∀ i, MeasurableSet (S i)) (hs : Summable fun i => ‖(μ i).real (S i) - 1‖)

noncomputable def restrictedMeasure : Measure ↥(restrictedSpace S) :=
  (Classical.choose (existsUnique_restricted_ambient hp hS hs).exists).comap Subtype.val

theorem restrictedMeasure_marginal (n : ℕ) :
    ((restrictedMeasure hp hS hs).restrict
      (referenceCylinder (fun i (x : ↥(restrictedSpace S)) => x.val i) S n)).map
        (fun x (i : Fin n) => x.val i) =
      ENNReal.ofReal (referenceTail (fun i => (μ i).real (S i)) n) •
        Measure.pi (fun i : Fin n => μ i) := by
  have h := (Classical.choose_spec (existsUnique_restricted_ambient hp hS hs).exists).1 n
  rw [restrictedMeasure,restricted_marginal hS,h,restrictedStage_projection]

variable {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
    [MeasurableAdd₂ W] {u : ∀ i, X i → W} {χ : ∀ i, X i → ℂ}

theorem restrictedMeasure_cylinderFormula
    (hu : ∀ i, Measurable (u i)) (hm : ∀ i, Measurable (χ i)) (hi : ∀ i, Integrable (χ i) (μ i))
    (h0 : ∀ i, ∀ x ∈ S i, u i x = 0) (h1 : ∀ i, ∀ x ∈ S i, χ i x = 1) :
    CylinderFormula (restrictedMeasure hp hS hs) (fun y => ∑' i, u i (y.val i))
      (fun y => ∏' i, χ i (y.val i))
      (referenceCylinder (fun i (y : ↥(restrictedSpace S)) => y.val i) S)
      (fun i => (μ i).real (S i)) (fun i => boxOperator (hu i) (hi i)) :=
  cylinderFormula_of_marginals
    (p := fun i (y : ↥(restrictedSpace S)) => y.val i)
    (fun i => (measurable_pi_apply i).comp measurable_subtype_coe) hS (fun y => y.property)
    hu hm hi h0 h1 (reference_mass_pos hp) hs (restrictedMeasure_marginal hp hS hs)

end Manin
