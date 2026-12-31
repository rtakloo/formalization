import Manin.BigWeight
import Manin.ContactCells

/-! Section 10. Keep the integral cell and the first contacts indexed
by primes of critical divisors. Each has exactly the same mass for
the new density, and its height vector is the projected shift. -/

namespace Manin
open MeasureTheory Set IsDedekindDomain
open scoped NumberField

variable {K : Type} [Field K] [NumberField K]
    {S : Finset (HeightOneSpectrum (𝓞 K))} {V : ℕ → HeightOneSpectrum (𝓞 K)}
    {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    (ℓ κ : J → ℝ)
    (F : J → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    (hcov : ∀ w, w ∉ S ↔ ∃ n, V n = w)

abbrev bigFields (j : ↥(bigCritical ℓ κ)) := F j.val

def bigRetain (v : ℕ) :
    ContactCell (bigFields ℓ κ F) hcov v → ContactCell F hcov v
  | none => none
  | some ⟨j,P⟩ => some ⟨j.val,P⟩

omit [DecidableEq J] in
theorem big_retain_injective (v : ℕ) : Function.Injective (bigRetain ℓ κ F hcov v) := by
  rintro (_ | ⟨⟨j,hj⟩,p⟩) (_ | ⟨⟨k,hk⟩,q⟩) h
  · rfl
  · cases h
  · cases h
  · change some (Sigma.mk j p : Σ i, (fieldRow (F i) hcov).primes v) = some ⟨k,q⟩ at h
    cases h
    rfl

theorem big_retain_contact (v : ℕ) (i : ContactCell (bigFields ℓ κ F) hcov v) :
    bigHeightProjection ℓ κ (cellShift F hcov v (bigRetain ℓ κ F hcov v i)) =
      cellShift (bigFields ℓ κ F) hcov v i ∧
    bigGain ℓ κ (cellShift F hcov v (bigRetain ℓ κ F hcov v i)) = 1 := by
  rcases i with _ | ⟨j,p⟩
  · exact ⟨map_zero _,big_gain_zero _ _⟩
  · exact big_critical_contact ℓ κ j _

omit [DecidableEq J] in
theorem big_retain_mass (v : ℕ) (i : ContactCell (bigFields ℓ κ F) hcov v) :
    cellMass (bigFields ℓ κ F) hcov (fun _ => .trivial) v i =
      cellMass F hcov (fun _ => .trivial) v (bigRetain ℓ κ F hcov v i) := by
  rcases i with _ | ⟨j,p⟩ <;> rfl

variable {X : Type} [MeasurableSpace X] (v : ℕ) (C : ContactCell F hcov v → Set X)

theorem big_retain_weight (μ : Measure X) {u : X → J → ℝ}
    (hc : ∀ i, MeasurableSet (C i))
    (hw : ∀ i, ∀ x ∈ C i, u x = cellShift F hcov v i)
    (i : ContactCell (bigFields ℓ κ F) hcov v) :
    (bigWeighted ℓ κ μ u).real (C (bigRetain ℓ κ F hcov v i)) =
      μ.real (C (bigRetain ℓ κ F hcov v i)) := by
  rw [big_weighted_cell ℓ κ μ u (hc _) (hw _),(big_retain_contact ℓ κ F hcov v i).2,one_mul]

omit [DecidableEq J] [MeasurableSpace X] in
theorem big_retain_cover :
    (⋃ i, C (bigRetain ℓ κ F hcov v i))ᶜ ⊆ (⋃ i, C i)ᶜ ∪
      ⋃ i, (C i \ ⋃ k, C (bigRetain ℓ κ F hcov v k)) := by
  intro x hx
  by_cases h : x ∈ ⋃ i, C i
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact Or.inr (mem_iUnion.mpr ⟨i,hi,hx⟩)
  · exact Or.inl h

end Manin
