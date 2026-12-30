import Manin.LocalBranches
import Manin.BranchEstimate

/-! §3, Lemma 3.2. One reference cell and one possible first-contact
cell for each coordinate prime. Higher residue degrees have empty cells. -/

namespace Manin
open IsDedekindDomain MeasureTheory
open scoped NumberField

variable {K : Type} [Field K] [NumberField K]
    {S : Finset (HeightOneSpectrum (𝓞 K))} {V : ℕ → HeightOneSpectrum (𝓞 K)}
    {I : Type*} [Fintype I] [DecidableEq I]
    (F : I → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    (hcov : ∀ w, w ∉ S ↔ ∃ n, V n = w)
    (t : ∀ j, IdealTwist (primeModulus (F j) S))

abbrev ContactCell (v : ℕ) :=
  Option (Σ j, (fieldRow (F j) hcov).primes v)

noncomputable def cellShift (v : ℕ) : ContactCell F hcov v → I → ℝ
  | none => 0
  | some p => Pi.single p.1 (Real.log (placeNorm V v))

noncomputable def cellMass (v : ℕ) : ContactCell F hcov v → ℂ
  | none => 1
  | some p => if (fieldRow (F p.1) hcov).degree v p.2 = 1 then
      branchPhase hcov (t p.1) v p.2 / (placeNorm V v : ℂ) else 0

omit [DecidableEq I] in
theorem contactCell_card_le (v : ℕ) :
    Fintype.card (ContactCell F hcov v) ≤ (∑ j, Module.finrank K (F j)) + 1 := by
  change Fintype.card (Option (Σ j, (fieldRow (F j) hcov).primes v)) ≤ _
  rw [Fintype.card_option,Fintype.card_sigma]
  refine Nat.add_le_add_right (Finset.sum_le_sum ?_) _
  intro j _
  rw [← Nat.cast_le (α := ENat),← ENat.card_eq_coe_fintype_card]
  exact relativePrimes_encard_le_finrank (F j) (V v)

theorem firstContact_cells (v : ℕ) :
    firstContact (placeNorm V) (fun j => twistRow hcov (t j)) v =
      ∑ i, atomMeasure (cellShift F hcov v i) (cellMass F hcov t v i) := by
  rw [firstContact_branches hcov F t v,Fintype.sum_option,Fintype.sum_sigma]
  refine congrArg (atomMeasure 0 1 + ·) ?_
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun P _ => ?_
  by_cases h : (fieldRow (F j) hcov).degree v P = 1
  · simp only [cellShift,cellMass,h,if_true]
  · simp only [cellShift,cellMass,h,if_false]
    apply VectorMeasure.ext
    intro s hs
    rw [atomMeasure_apply _ _ hs]
    simp

end Manin
