import Manin.CellVariation
import Manin.ContactCells

/-! §3, Lemma 3.2. Pass from estimates on the individual contact cells
to the variation estimate used in Lemma 3.3. -/

namespace Manin
open MeasureTheory IsDedekindDomain Filter Asymptotics Set
open scoped NumberField

variable {K : Type} [Field K] [NumberField K]
    {S : Finset (HeightOneSpectrum (𝓞 K))} {V : ℕ → HeightOneSpectrum (𝓞 K)}
    {I : Type*} [Fintype I] [DecidableEq I]
    (F : I → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    (hcov : ∀ w, w ∉ S ↔ ∃ n, V n = w)
    (t : ∀ j, IdealTwist (primeModulus (F j) S))
    {X : ℕ → Type} [∀ v, MeasurableSpace (X v)]
    {μ : ∀ v, Measure (X v)} [∀ v, IsFiniteMeasure (μ v)]
    {u : ∀ v, X v → I → ℝ} {χ : ∀ v, X v → ℂ}
    (C : ∀ v, ContactCell F hcov v → Set (X v))

theorem localEstimate_of_cells (hu : ∀ v, Measurable (u v))
    (hi : ∀ v, Integrable (χ v) (μ v)) (hn : ∀ v y, ‖χ v y‖ ≤ 1)
    (hc : ∀ v i, MeasurableSet (C v i))
    (hd : ∀ v, Pairwise (fun i j => Disjoint (C v i) (C v j)))
    (hw : ∀ v i, ∀ y ∈ C v i, u v y = cellShift F hcov v i)
    (ha : (fun v => (μ v).real (⋃ i, C v i)ᶜ) =O[atTop]
      (fun v => placeNorm V v ^ (-(1 + (1 / 2 : ℝ)))))
    {D : ℝ} (hD : 0 ≤ D)
    (he : ∀ᶠ v in atTop, ∀ i, ‖(∫ y in C v i, χ v y ∂μ v) - cellMass F hcov t v i‖ ≤
      D * placeNorm V v ^ (-(1 + (1 / 2 : ℝ)))) :
    LocalEstimate (placeNorm V) (1 / 2) (fun j => twistRow hcov (t j)) μ u χ := by
  let b (v) (i : ContactCell F hcov v) := ‖(∫ y in C v i, χ v y ∂μ v) - cellMass F hcov t v i‖
  refine ⟨fun v => 4 * ((μ v).real (⋃ i, C v i)ᶜ + ∑ i, b v i),?_,?_⟩
  · intro v
    rw [firstContact_cells F hcov t v]
    exact variation_of_cell_integrals (hu v) (hi v) (hn v) (hc v) (hd v) (hw v) _
  · refine isBigO_cell_errors (b := b) (contactCell_card_le F hcov) ha hD ?_
    filter_upwards [he] with v hv
    intro i
    dsimp only [b]
    rw [norm_norm,Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans
      (one_lt_placeNorm V v).le) _)]
    exact hv i

end Manin
