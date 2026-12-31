import Manin.UnitaryPlace
import Manin.UnitaryAtom
import Manin.UnitaryTupleDivision

/-! §19. A square in the tuple norm comes from one place of degree
at least two or from a second hit after division. The latter place
can equal the first and can lie in a different labeled field. -/

namespace Manin

open NumberField
open scoped Classical nonZeroDivisors

variable {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) {p : ℕ} {S : Finset ℕ}

theorem unitary_collision_iff (hs : ∀ i, UnitaryRaySupport (q i) S) (hp : p.Prime) (ho : p ∉ S)
    (J : UnitaryTuple q) :
    p ^ 2 ∣ unitaryTupleNorm q J ↔
      ∃ v ∈ unitaryPlaces K p, unitaryHits q v J ∧
        (p ^ 2 ≤ unitaryPlaceNorm v ∨
          ∃ M, J = unitaryTimes q (unitaryAtom q v) M ∧
            ∃ w ∈ unitaryPlaces K p, unitaryHits q w M) := by
  constructor
  · intro hd
    have hpJ : p ∣ unitaryTupleNorm q J := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd
    obtain ⟨v, hv, hJ⟩ := (unitary_dvd_tuple_iff q J hp).mp hpJ
    refine ⟨v, hv, hJ, ?_⟩
    rcases unitary_place_norm_cases hp hv with he | he
    · obtain ⟨M, hm⟩ := (unitary_times_exists q _ J).mp ((unitary_atom_dvd q hs hv ho J).mpr hJ)
      rw [← hm, unitary_times_norm, unitary_atom_norm q hs hv ho, he, pow_two] at hd
      exact Or.inr ⟨M, hm.symm, (unitary_dvd_tuple_iff q M hp).mp
        (Nat.dvd_of_mul_dvd_mul_left hp.pos hd)⟩
    · exact Or.inl he
  · rintro ⟨v, hv, hJ, he | ⟨M, hm, hw⟩⟩
    · obtain ⟨M, hm⟩ := (unitary_times_exists q _ J).mp ((unitary_atom_dvd q hs hv ho J).mpr hJ)
      rw [← hm, unitary_times_norm, unitary_atom_norm q hs hv ho]
      have hd := (unitary_place_norm_dvd_cases hp hv).resolve_left (by
        intro h
        rw [h] at he
        exact not_le_of_gt (lt_self_pow₀ hp.one_lt (by decide : 1 < 2)) he)
      exact hd.trans (dvd_mul_right _ _)
    · rw [hm, unitary_times_norm, unitary_atom_norm q hs hv ho, pow_two]
      exact mul_dvd_mul (unitary_place_dvd hv) ((unitary_dvd_tuple_iff q M hp).mpr hw)

theorem unitary_unique_hit (hs : ∀ i, UnitaryRaySupport (q i) S) (hp : p.Prime) (ho : p ∉ S)
    (J : UnitaryTuple q) (hn : ¬ p ^ 2 ∣ unitaryTupleNorm q J) (hd : p ∣ unitaryTupleNorm q J) :
    ∃! v, v ∈ unitaryLinearPlaces K p ∧ unitaryHits q v J := by
  obtain ⟨v, hv, hJ⟩ := (unitary_dvd_tuple_iff q J hp).mp hd
  have hbad := mt (unitary_collision_iff q hs hp ho J).mpr hn
  have he : unitaryPlaceNorm v = p :=
    (unitary_place_norm_cases hp hv).resolve_right fun h => hbad ⟨v, hv, hJ, Or.inl h⟩
  refine ⟨v, ⟨Finset.mem_filter.mpr ⟨hv, he⟩, hJ⟩, ?_⟩
  rintro w ⟨hw, hwJ⟩
  obtain ⟨M, hm⟩ := (unitary_times_exists q _ J).mp ((unitary_atom_dvd q hs hv ho J).mpr hJ)
  rw [← hm, unitary_hits_atom q hs hv ho w] at hwJ
  exact hwJ.resolve_right fun h => hbad
    ⟨v, hv, hJ, Or.inr ⟨M, hm.symm, w, (Finset.mem_filter.mp hw).1, h⟩⟩

end Manin
