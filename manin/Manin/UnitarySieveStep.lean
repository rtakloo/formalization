import Manin.UnitaryAvoid
import Manin.UnitaryCollision
import Manin.UnitaryTupleBound

namespace Manin
open Filter Topology IsDedekindDomain NumberField
open scoped Classical nonZeroDivisors

variable {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
variable (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ)

variable {S T : Finset ℕ} {p : ℕ}

private theorem pass_atom (hs : ∀ i, UnitaryRaySupport (q i) S)
    (hp : p.Prime) (ho : p ∉ S) (ht : ∀ r ∈ T, Nat.Prime r) (hn : p ∉ T)
    (v : UnitaryPlace K) (hv : v ∈ unitaryPlaces K p) (J : UnitaryTuple q) :
    unitaryGood q T (unitaryTimes q (unitaryAtom q v) J) ↔ unitaryGood q T J := by
  unfold unitaryGood
  refine forall_congr' fun r => forall_congr' fun hr => ?_
  rw [unitary_times_norm,unitary_atom_norm q hs hv ho,unitary_place_norm hp hv,
    (Nat.coprime_pow_primes _ _ (ht r hr) hp (by rintro rfl; contradiction)).dvd_mul_left]

private theorem partition (hs : ∀ i, UnitaryRaySupport (q i) S)
    (hp : p.Prime) (ho : p ∉ S) (c : UnitaryLabels q) (X : ι → ℝ) :
    unitaryPopulation q I (unitaryGood q (insert p T)) c X =
      unitaryPopulation q I (fun J => unitaryGood q T J ∧ ¬ p ∣ unitaryTupleNorm q J) c X +
      ∑ v ∈ unitaryLinearPlaces K p,
        unitaryPopulation q I (fun J => unitaryHits q v J ∧ unitaryGood q (insert p T) J) c X := by
  let B := unitaryBoxes q I c X
  have hc (e : UnitaryTuple q → Prop) :
      unitaryPopulation q I e c X = ∑ J ∈ B, if e J then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    rfl
  simp only [hc]
  rw [Finset.sum_comm (s := unitaryLinearPlaces K p),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro J _
  have hiff : unitaryGood q (insert p T) J ↔
      ¬ p^2 ∣ unitaryTupleNorm q J ∧ unitaryGood q T J := by
    simp [unitaryGood]
  by_cases h : unitaryGood q (insert p T) J
  · obtain ⟨hn,ht⟩ := hiff.mp h
    by_cases hd : p ∣ unitaryTupleNorm q J
    · obtain ⟨v,⟨hv,hh⟩,hu⟩ := unitary_unique_hit q hs hp ho J hn hd
      rw [Finset.sum_eq_single_of_mem v hv]
      · simp [h,hd,hh]
      intro w hw hne
      have hno : ¬ unitaryHits q w J := fun he => hne (hu w ⟨hw,he⟩)
      simp [hno]
    · have hno (v : UnitaryPlace K) (hv : v ∈ unitaryLinearPlaces K p) :
          ¬ unitaryHits q v J := fun he =>
        hd ((unitary_dvd_tuple_iff q J hp).mpr ⟨v,(Finset.mem_filter.mp hv).1,he⟩)
      rw [if_pos h, if_pos ⟨ht,hd⟩, eq_comm, add_eq_left]
      apply Finset.sum_eq_zero
      intro v hv
      exact if_neg (fun e => hno v hv e.1)
  · have hno : ¬(unitaryGood q T J ∧ ¬ p ∣ unitaryTupleNorm q J) :=
      fun e => h (hiff.mpr ⟨fun h2 => e.2 (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) h2),e.1⟩)
    rw [if_neg h,if_neg hno]
    simp [h]

theorem unitary_sieve_step (hs : ∀ i, UnitaryRaySupport (q i) S)
    (hp : p.Prime) (ho : p ∉ S) (ht : ∀ r ∈ T, Nat.Prime r) (hn : p ∉ T)
    {A : ℝ} (h : UnitaryLimit q I (unitaryGood q T) A) :
    UnitaryLimit q I (unitaryGood q (insert p T)) (A * unitarySieveFactor K p) := by
  have h0 := unitary_avoid_limit q I hs hp ho (unitaryGood q T)
    (pass_atom q hs hp ho ht hn) h
  let Z := A * ∏ i, (unitaryLocalZeta (K i) p)⁻¹
  have hv (v : UnitaryPlace K) (hv : v ∈ unitaryLinearPlaces K p) :
      UnitaryLimit q I (fun J => unitaryHits q v J ∧ unitaryGood q (insert p T) J)
        (Z / (p : ℝ)) := by
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hv
    have heq (J : UnitaryTuple q) :
        unitaryGood q (insert p T) (unitaryTimes q (unitaryAtom q v) J) ↔
        unitaryGood q T J ∧ ¬ p ∣ unitaryTupleNorm q J := by
      rw [← pass_atom q hs hp ho ht hn v hm J]
      simp only [unitaryGood,Finset.forall_mem_insert,unitary_times_norm,
        unitary_atom_norm q hs hm ho,he,pow_two,mul_dvd_mul_iff_left hp.ne_zero,and_comm]
    have H := unitary_limit_division q I (unitaryAtom q v) _ _ heq h0
    simp only [unitary_atom_dvd q hs hm ho,unitary_atom_norm q hs hm ho,he] at H
    exact H
  intro c
  have H := (h0 c).add (tendsto_finset_sum _ (fun v hm => hv v hm c))
  convert H using 1
  · funext X
    rw [partition q I hs hp ho,add_div,Finset.sum_div]
  · rw [Finset.sum_const,nsmul_eq_mul]
    unfold unitarySieveFactor Z
    ring_nf

theorem unitary_finite_sieve {a b : ι → ℝ}
    (h : ∀ i, 2 ≤ Module.finrank ℚ (K i) → NarrowGRS (q i))
    (hi : ∀ i, UnitaryInterval (I i) (a i) (b i))
    (hs : ∀ i, UnitaryRaySupport (q i) S)
    (ht : ∀ p ∈ T, Nat.Prime p ∧ p ∉ S) :
    UnitaryLimit q I (unitaryGood q T) (unitaryBoxMain q a b * ∏ p ∈ T, unitarySieveFactor K p) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [show unitaryGood q ∅ = fun _ => True by funext J; simp [unitaryGood], Finset.prod_empty,mul_one]
    exact unitary_boxes_limit q I h hi
  | @insert p T hn ih =>
    have hT := fun r hr => ht r (Finset.mem_insert_of_mem hr)
    obtain ⟨hp,ho⟩ := ht p (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert hn,mul_comm (unitarySieveFactor K p),← mul_assoc]
    exact unitary_sieve_step q I hs hp ho (fun r hr => (hT r hr).1) hn (ih hT)

end Manin
