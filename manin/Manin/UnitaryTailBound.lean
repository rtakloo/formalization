import Manin.UnitaryCollision
import Manin.UnitaryTupleBound

namespace Manin
open Filter Topology IsDedekindDomain NumberField
open scoped Classical nonZeroDivisors

variable {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
variable (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ)

theorem unitary_population_mono {e f : UnitaryTuple q → Prop} (h : ∀ J, e J → f J)
    (c : UnitaryLabels q) (X : ι → ℝ) :
    unitaryPopulation q I e c X ≤ unitaryPopulation q I f c X := by
  unfold unitaryPopulation
  exact Nat.cast_le.mpr (Finset.card_le_card (fun J hj => by
    simp only [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1,h J hj.2⟩))

theorem unitary_population_cover {α : Type} (s : Finset α) (e : UnitaryTuple q → Prop)
    (f : α → UnitaryTuple q → Prop) (h : ∀ J, e J → ∃ v ∈ s, f v J)
    (c : UnitaryLabels q) (X : ι → ℝ) :
    unitaryPopulation q I e c X ≤ ∑ v ∈ s, unitaryPopulation q I (f v) c X := by
  let B := unitaryBoxes q I c X
  have hh : B.filter e ⊆ s.biUnion (fun v => B.filter (f v)) := by
    intro J hj
    obtain ⟨hJ,he⟩ := Finset.mem_filter.mp hj
    obtain ⟨v,hv,hf⟩ := h J he
    exact Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_filter.mpr ⟨hJ,hf⟩⟩
  unfold unitaryPopulation
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr ((Finset.card_le_card hh).trans Finset.card_biUnion_le)

theorem unitary_population_or (e f : UnitaryTuple q → Prop)
    (c : UnitaryLabels q) (X : ι → ℝ) :
    unitaryPopulation q I (fun J => e J ∨ f J) c X ≤
      unitaryPopulation q I e c X + unitaryPopulation q I f c X := by
  let B := unitaryBoxes q I c X
  have he : unitaryPopulation q I (fun J => e J ∨ f J) c X =
      ((B.filter e ∪ B.filter f).card : ℝ) := by
    unfold unitaryPopulation
    congr 2
    ext
    simp [B,and_or_left]
  rw [he,unitaryPopulation,unitaryPopulation,← Nat.cast_add]
  exact Nat.cast_le.mpr (Finset.card_union_le _ _)

variable {S : Finset ℕ} {p : ℕ} {C : ℝ}

private theorem count_prime (hs : ∀ i, UnitaryRaySupport (q i) S)
    (hp : p.Prime) (ho : p ∉ S) (h : UnitaryLinear q I C) (hc : 0 < C)
    (c : UnitaryLabels q) (X : ι → ℝ) (hx : ∀ i, 0 < X i) :
    unitaryPopulation q I (fun J => p ∣ unitaryTupleNorm q J) c X ≤
      (∑ i, Module.finrank ℚ (K i) : ℕ) * (C * unitaryVolume X / p) := by
  refine (unitary_population_cover q I (unitaryPlaces K p) _ (unitaryHits q)
    (fun J => (unitary_dvd_tuple_iff q J hp).mp) c X).trans ?_
  have hv := unitary_volume_pos hx
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (unitary_places_card K p))
    (by positivity : 0 ≤ C * unitaryVolume X / (p : ℝ)))
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun v hm => ?_
  have he := unitary_div_bound q I h (unitaryAtom q v) c X hx
  simp only [unitary_atom_dvd q hs hm ho,unitary_atom_norm q hs hm ho] at he
  refine he.trans (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hp.pos)
    (Nat.cast_le.mpr (Nat.le_of_dvd ?_ (unitary_place_dvd hm))))
  rw [← unitary_atom_norm q hs hm ho]
  exact unitary_tuple_norm_pos _ _

theorem unitary_prime_bound (hs : ∀ i, UnitaryRaySupport (q i) S)
    (hp : p.Prime) (h : UnitaryLinear q I C) (hc : 0 < C)
    (c : UnitaryLabels q) (X : ι → ℝ) (hx : ∀ i, 0 < X i) :
    unitaryPopulation q I (fun J => p ∣ unitaryTupleNorm q J) c X ≤
      ((∑ i, Module.finrank ℚ (K i) : ℕ) : ℝ) * C * unitaryVolume X / p := by
  by_cases ho : p ∈ S
  · have hv := unitary_volume_pos hx
    have he : unitaryPopulation q I (fun J => p ∣ unitaryTupleNorm q J) c X = 0 := by
      unfold unitaryPopulation
      simp [unitary_omitted_not_dvd q hs hp ho]
    rw [he]
    positivity
  · exact (count_prime q I hs hp ho h hc c X hx).trans_eq (by ring)

theorem unitary_square_bound (hs : ∀ i, UnitaryRaySupport (q i) S)
    (hp : p.Prime) (ho : p ∉ S) (h : UnitaryLinear q I C) (hc : 0 < C)
    (c : UnitaryLabels q) (X : ι → ℝ) (hx : ∀ i, 0 < X i) :
    let D := ((∑ i, Module.finrank ℚ (K i) : ℕ) : ℝ)
    unitaryPopulation q I (fun J => p^2 ∣ unitaryTupleNorm q J) c X ≤
      D * (D+1) * C * unitaryVolume X / (p : ℝ)^2 := by
  intro D
  have hv := unitary_volume_pos hx
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  let f := fun v J => unitaryHits q v J ∧ p^2 ∣ unitaryTupleNorm q J
  refine (unitary_population_cover q I (unitaryPlaces K p) _ f ?_ c X).trans ?_
  · intro J hJ
    obtain ⟨v,hm,hv,_⟩ := (unitary_collision_iff q hs hp ho J).mp hJ
    exact ⟨v,hm,hv,hJ⟩
  let Y := C * unitaryVolume X / (p : ℝ)^2
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hu : ((unitaryPlaces K p).card : ℝ) ≤ D := Nat.cast_le.mpr (unitary_places_card K p)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hu
    (show 0 ≤ (D+1)*Y by positivity)).trans_eq (by unfold Y; ring))
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun v hm => ?_
  let A := unitaryAtom q v
  rcases unitary_place_norm_cases hp hm with he|he
  · have hx' (i : ι) : 0 < unitaryDivScale q A X i :=
      div_pos (hx i) (zero_lt_one.trans_le (one_le_idealNorm _))
    have ht := unitary_prime_bound q I hs hp h hc (unitaryDivClass q A c) _ hx'
    have hd := unitary_population_division q I A (fun J => p^2 ∣ unitaryTupleNorm q J) c X
    have hn : unitaryTupleNorm q A = p := (unitary_atom_norm q hs hm ho).trans he
    have hdv (J : UnitaryTuple q) :
        (∀ i, (A i).val ∣ (J i).val) ↔ unitaryHits q v J := unitary_atom_dvd q hs hm ho J
    simp only [hdv,unitary_times_norm,hn,pow_two,mul_dvd_mul_iff_left hp.ne_zero] at hd
    unfold f
    rw [pow_two, hd]
    refine ht.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (show D ≤ D+1 by linarith) hy))
    rw [unitary_div_volume,hn]
    unfold D Y
    ring
  · have ht := unitary_div_bound q I h (unitaryAtom q v) c X hx
    simp only [unitary_atom_dvd q hs hm ho,unitary_atom_norm q hs hm ho] at ht
    exact (unitary_population_mono q I (e := f v) (f := unitaryHits q v)
      (fun _ hh => hh.1) c X).trans (ht.trans
        ((div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hp')
          (by exact_mod_cast he)).trans (le_mul_of_one_le_left hy (by linarith))))

end Manin
