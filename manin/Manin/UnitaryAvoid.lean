import Manin.UnitaryTupleDivision
import Manin.UnitaryAtom
import Manin.UnitaryPlace
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! A35. Remove all places above a rational prime, one labeled prime
ideal at a time. The unrestricted division step removes all its powers. -/

namespace Manin

open NumberField Filter Topology
open scoped Classical nonZeroDivisors

variable {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
variable (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ)

theorem unitary_places_product (K : ι → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (p : ℕ) :
    (∏ v ∈ unitaryPlaces K p, (1 - (unitaryPlaceNorm v : ℝ)⁻¹)) =
      ∏ i, (unitaryLocalZeta (K i) p)⁻¹ := by
  rw [unitaryPlaces, Finset.prod_sigma]
  simp_rw [unitary_local_zeta_inv, unitaryPlaceNorm]

private theorem avoid_subtract (e f : UnitaryTuple q → Prop) {A B : ℝ}
    (he : UnitaryLimit q I e A) (hf : UnitaryLimit q I (fun J => f J ∧ e J) B) :
    UnitaryLimit q I (fun J => e J ∧ ¬ f J) (A - B) := by
  intro c
  refine ((he c).sub (hf c)).congr' (.of_forall fun X => ?_)
  rw [sub_eq_iff_eq_add]
  unfold unitaryPopulation
  let W := unitaryBoxes q I c X
  let L := W.filter fun J => e J ∧ ¬ f J
  let R := W.filter fun J => f J ∧ e J
  have hd : Disjoint L R := by
    refine Finset.disjoint_left.mpr fun J h₁ h₂ => ?_
    exact (Finset.mem_filter.mp h₁).2.2 (Finset.mem_filter.mp h₂).2.1
  have hu : W.filter e = L ∪ R := by
    ext J
    simp only [L, R, Finset.mem_filter, Finset.mem_union]
    tauto
  have hc : ((W.filter e).card : ℝ) = L.card + (R.card : ℝ) := by
    rw [hu, Finset.card_union_of_disjoint hd, Nat.cast_add]
  rw [hc, add_div]
  unfold L R W
  congr!

variable {S : Finset ℕ} {p : ℕ} (hs : ∀ i, UnitaryRaySupport (q i) S)
include hs

private theorem avoid_one {v : UnitaryPlace K} (hv : v ∈ unitaryPlaces K p)
    (ho : p ∉ S) (e : UnitaryTuple q → Prop)
    (he : ∀ J, e (unitaryTimes q (unitaryAtom q v) J) ↔ e J)
    {A : ℝ} (h : UnitaryLimit q I e A) :
    UnitaryLimit q I (fun J => e J ∧ ¬ unitaryHits q v J)
      (A * (1 - (unitaryPlaceNorm v : ℝ)⁻¹)) := by
  have ht := unitary_limit_division q I (unitaryAtom q v) e e he h
  simp_rw [unitary_atom_dvd q hs hv ho, unitary_atom_norm q hs hv ho] at ht
  rw [mul_sub, mul_one, ← div_eq_mul_inv]
  exact avoid_subtract q I e (unitaryHits q v) h ht

private theorem avoid_places (ho : p ∉ S) (e : UnitaryTuple q → Prop)
    (he : ∀ v ∈ unitaryPlaces K p, ∀ J, e (unitaryTimes q (unitaryAtom q v) J) ↔ e J)
    {A : ℝ} (h : UnitaryLimit q I e A) (T : Finset (UnitaryPlace K))
    (hT : T ⊆ unitaryPlaces K p) :
    UnitaryLimit q I (fun J => e J ∧ ∀ v ∈ T, ¬ unitaryHits q v J)
      (A * ∏ v ∈ T, (1 - (unitaryPlaceNorm v : ℝ)⁻¹)) := by
  induction T using Finset.induction_on with
  | empty => simpa using h
  | @insert v T hv ih =>
    have hv' := hT (Finset.mem_insert_self v T)
    let f := fun J => e J ∧ ∀ w ∈ T, ¬ unitaryHits q w J
    have hf (J : UnitaryTuple q) : f (unitaryTimes q (unitaryAtom q v) J) ↔ f J := by
      unfold f
      rw [he v hv' J]
      refine and_congr_right fun _ => forall_congr' fun w => forall_congr' fun hw => ?_
      have hne : w ≠ v := fun h => hv (h ▸ hw)
      rw [unitary_hits_atom q hs hv' ho, or_iff_right hne]
    have ht := avoid_one q I hs hv' ho f hf (ih (Finset.subset_insert _ _ |>.trans hT))
    rw [Finset.prod_insert hv, mul_comm (1 - _), ← mul_assoc]
    have heq : (fun J => e J ∧ ∀ w ∈ insert v T, ¬ unitaryHits q w J) =
        (fun J => f J ∧ ¬ unitaryHits q v J) := by
      funext J
      apply propext
      simp only [Finset.forall_mem_insert, f]
      tauto
    rw [heq]
    exact ht

theorem unitary_avoid_limit (hp : p.Prime) (ho : p ∉ S) (e : UnitaryTuple q → Prop)
    (he : ∀ v ∈ unitaryPlaces K p, ∀ J, e (unitaryTimes q (unitaryAtom q v) J) ↔ e J)
    {A : ℝ} (h : UnitaryLimit q I e A) :
    UnitaryLimit q I (fun J => e J ∧ ¬ p ∣ unitaryTupleNorm q J)
      (A * ∏ i, (unitaryLocalZeta (K i) p)⁻¹) := by
  have ht := avoid_places q I hs ho e he h (unitaryPlaces K p) (Finset.Subset.refl _)
  rw [unitary_places_product] at ht
  simpa only [unitary_dvd_tuple_iff q _ hp, not_exists, not_and] using ht

end Manin
