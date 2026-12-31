import Manin.UnitaryPack
import Manin.UnitaryInfinity

namespace Manin
open NumberField IsDedekindDomain
open scoped Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}

abbrev UnitaryFront (S : Finset (PrimeAway q)) :=
  UnitaryInfinity K × UnitaryBlock (unitaryExtra 1 q) × UnitaryBlock S

noncomputable def unitaryFront (S : Finset (PrimeAway q)) : UnitaryFront S →* NarrowIdele K where
  toFun a := unitaryInfinityIn K a.1 * unitaryPack (unitaryExtra 1 q) a.2.1 * unitaryPack S a.2.2
  map_one' := by simp
  map_mul' x y := by simp only [Prod.fst_mul, Prod.snd_mul, map_mul]; ac_rfl

noncomputable def unitaryRead (S : Finset (PrimeAway q)) (x : NarrowIdele K) : UnitaryFront S :=
  (unitaryInfinityOut K x, fun i => unitaryAt (narrowPlace i.val) x,
    fun i => unitaryAt (narrowPlace i.val) x)

theorem unitaryFront_continuous (S : Finset (PrimeAway q)) : Continuous (unitaryFront S) :=
  (((unitaryInfinityIn_continuous K).comp continuous_fst).mul
    ((unitaryPack_continuous _).comp continuous_snd.fst)).mul
      ((unitaryPack_continuous _).comp continuous_snd.snd)

theorem unitaryRead_continuous (S : Finset (PrimeAway q)) : Continuous (unitaryRead S) :=
  (unitaryInfinityOut_continuous K).prodMk ((continuous_pi fun _ => unitaryAt_continuous _).prodMk
    (continuous_pi fun _ => unitaryAt_continuous _))

theorem unitaryFront_arch {S : Finset (PrimeAway q)} (a : UnitaryFront S) :
    (unitaryFront S a).val.1 = (unitaryInfinityIn K a.1).val.1 := by
  change (unitaryInfinityIn K a.1).val.1 * (unitaryPack _ a.2.1).val.1 *
    (unitaryPack _ a.2.2).val.1 = _
  rw [unitaryPack_infinite, unitaryPack_infinite, mul_one, mul_one]

private theorem finite_values {S : Finset (PrimeAway q)} (a : UnitaryFront S)
    (v : HeightOneSpectrum (𝓞 K)) :
    unitaryAt v (unitaryFront S a) =
      unitaryAt v (unitaryPack _ a.2.1) * unitaryAt v (unitaryPack _ a.2.2) := by
  have h : unitaryAt v (unitaryInfinityIn K a.1) = 1 := Units.ext rfl
  change unitaryAt v (unitaryInfinityIn K a.1 * unitaryPack _ a.2.1 * unitaryPack _ a.2.2) = _
  rw [map_mul, map_mul, h, one_mul]

private theorem apart (i : ↥(unitaryExtra 1 q)) (P : PrimeAway q) :
    narrowPlace i.val ≠ narrowPlace P := by
  intro e
  have h : (narrowPlace i.val).asIdeal ∣ q.val := (unitaryExtra_mem i.val).mp i.property
  rw [e] at h
  exact P.property.2 h

theorem unitaryFront_left {S : Finset (PrimeAway q)} (a : UnitaryFront S)
    (i : ↥(unitaryExtra 1 q)) :
    unitaryAt (narrowPlace i.val) (unitaryFront S a) = a.2.1 i := by
  rw [finite_values, unitaryAt_pack, unitaryAt_outside _ _ (fun j => apart i j.val), mul_one]

theorem unitaryFront_right {S : Finset (PrimeAway q)} (a : UnitaryFront S) (i : S) :
    unitaryAt (narrowPlace i.val) (unitaryFront S a) = a.2.2 i := by
  rw [finite_values, unitaryAt_pack, unitaryAt_outside _ _ (fun j => (apart j i.val).symm), one_mul]

theorem unitaryFront_other {S : Finset (PrimeAway q)} (a : UnitaryFront S)
    (v : HeightOneSpectrum (𝓞 K)) (h : v ∉ unitarySelected S) :
    unitaryAt v (unitaryFront S a) = 1 := by
  rw [finite_values, unitaryAt_outside a.2.1 v (fun i e => h (by
    rw [e]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ i.property))),
    unitaryAt_outside a.2.2 v (fun i e => h (by
    rw [e]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ i.property))), one_mul]

theorem unitaryFront_read {S : Finset (PrimeAway q)} (x : NarrowIdele K)
    (v : HeightOneSpectrum (𝓞 K)) (h : v ∈ unitarySelected S) :
    unitaryAt v (unitaryFront S (unitaryRead S x)) = unitaryAt v x := by
  rcases Finset.mem_union.mp h with hl | hr
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hl
    exact unitaryFront_left _ ⟨p, hp⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    exact unitaryFront_right _ ⟨p, hp⟩

end Manin
