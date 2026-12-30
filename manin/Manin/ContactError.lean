import Manin.KernelLinear
import Manin.PrimeContacts

/-! §3, Lemma 3.3, Step 2. The signed difference of the weighted
pushforward and the degree-one approximation represents the corresponding
operator error, including the atom at zero for the identity. -/

namespace Manin

open MeasureTheory
open scoped BoundedContinuousFunction

variable {W : Type*} [MeasurableSpace W] {Y : Type} [MeasurableSpace Y]
    {μ : Measure Y} {u : Y → W} {χ : Y → ℂ}

/-- The complex point mass of weight z at w. -/
noncomputable def atomMeasure (w : W) (z : ℂ) : ComplexMeasure W :=
  boxMeasure (Measure.dirac ()) (fun _ => w) (fun _ => z)

theorem atomMeasure_apply (w : W) (z : ℂ) {s : Set W} (hs : MeasurableSet s) :
    atomMeasure w z s = s.indicator (fun _ => z) w := by
  rw [atomMeasure, boxMeasure_apply measurable_const (integrable_const _) hs]
  by_cases h : w ∈ s <;> simp [Set.indicator, h]

/-- The measure to which the local variation estimate applies. -/
noncomputable def contactError [Zero W] (μ : Measure Y) (u : Y → W) (χ : Y → ℂ)
    (d : ℕ → ℕ) (w : ℕ → W) (z : ℕ → ℂ) (m : ℕ) : ComplexMeasure W :=
  boxMeasure μ u χ - (atomMeasure 0 1 +
    ∑ i ∈ Finset.range m, if d i = 1 then atomMeasure (w i) (z i) else 0)

variable [NormedAddCommGroup W] [BorelSpace W]

theorem kernelMeasure_boxOperator (hu : Measurable u) (hi : Integrable χ μ) :
    KernelMeasure (boxOperator hu hi) (boxMeasure μ u χ) :=
  ⟨Y, inferInstance, μ, u, χ, hu, hi, boxOperator_apply hu hi, rfl⟩

theorem kernelMeasure_atomShift (w : W) (z : ℂ) :
    KernelMeasure (atomShift w z) (atomMeasure w z) :=
  kernelMeasure_boxOperator (μ := Measure.dirac ()) (u := fun _ => w) (χ := fun _ => z)
    measurable_const (integrable_const _)

theorem kernelMeasure_contactError (hu : Measurable u) (hi : Integrable χ μ)
    (d : ℕ → ℕ) (w : ℕ → W) (z : ℕ → ℂ) (m : ℕ) :
    KernelMeasure (boxOperator hu hi - (1 + ∑ i ∈ Finset.range m,
      degreeOneShift (d i) (w i) (z i))) (contactError μ u χ d w z m) := by
  unfold contactError
  refine kernelMeasure_sub (kernelMeasure_boxOperator hu hi) (kernelMeasure_add ?_ ?_)
  · have he : atomShift (0 : W) 1 = 1 := by
      ext F t
      change atomShift (0 : W) 1 F t = F t
      rw [atomShift_apply, sub_zero, one_mul]
    rw [← he]
    exact kernelMeasure_atomShift _ _
  · refine kernelMeasure_finset_sum _ fun i _ => ?_
    unfold degreeOneShift
    split
    · exact kernelMeasure_atomShift _ _
    · exact kernelMeasure_zero W

end Manin
