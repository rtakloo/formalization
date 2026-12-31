import Manin.UnitaryTuple

/-! A35. Insert one prime at its own label. Two copies of the same
field have separate labels, so their prime divisors remain distinct. -/

namespace Manin

open NumberField IsDedekindDomain
open scoped Classical nonZeroDivisors

variable {ι : Type} {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
  (q : ∀ i, (Ideal (𝓞 (K i)))⁰)

/-- The default at a prime of the modulus is the identity tuple. -/
noncomputable def unitaryAtom (v : UnitaryPlace K) : UnitaryTuple q :=
  let one : UnitaryTuple q := fun _ => ⟨1, one_ne_zero, isCoprime_one_left⟩
  Function.update one v.1
    (if h : v.2.asIdeal ∣ (q v.1).val then one v.1
     else ⟨v.2.asIdeal, v.2.ne_bot, primeAway_coprime (q := q v.1) ⟨_, v.2.prime, h⟩⟩)

theorem unitary_atom_ne (v : UnitaryPlace K) {i : ι} (h : i ≠ v.1) :
    ((unitaryAtom q v) i).val = 1 := by
  unfold unitaryAtom
  rw [Function.update_of_ne h]

variable [Fintype ι] {S : Finset ℕ} {p : ℕ} {v : UnitaryPlace K}
  (hs : ∀ i, UnitaryRaySupport (q i) S) (hv : v ∈ unitaryPlaces K p) (hp : p ∉ S)

include hs hv hp

theorem unitary_atom_same : ((unitaryAtom q v) v.1).val = v.2.asIdeal := by
  have h : rationalPrimeBelow v.2 = p :=
    unitary_mem_above.mp (Finset.mem_sigma.mp hv).2
  have he : ¬ v.2.asIdeal ∣ (q v.1).val := fun hd => hp (h ▸ (hs v.1 v.2).mp hd)
  unfold unitaryAtom
  rw [Function.update_self, dif_neg he]

theorem unitary_atom_norm : unitaryTupleNorm q (unitaryAtom q v) = unitaryPlaceNorm v := by
  rw [unitaryTupleNorm, Finset.prod_eq_single v.1]
  · rw [unitary_atom_same q hs hv hp]
    rfl
  · intro i _ hi
    rw [unitary_atom_ne q v hi, map_one]
  · exact fun hn => (hn (Finset.mem_univ _)).elim

theorem unitary_atom_dvd (J : UnitaryTuple q) :
    (∀ i, ((unitaryAtom q v) i).val ∣ (J i).val) ↔ unitaryHits q v J := by
  constructor
  · intro h
    simpa only [unitary_atom_same q hs hv hp, unitaryHits] using h v.1
  · intro h i
    by_cases hi : i = v.1
    · subst i
      rw [unitary_atom_same q hs hv hp]
      exact h
    · rw [unitary_atom_ne q v hi]
      exact one_dvd _

theorem unitary_hits_atom_iff (w : UnitaryPlace K) :
    unitaryHits q w (unitaryAtom q v) ↔ w = v := by
  constructor
  · rintro h
    rcases v with ⟨i, v⟩
    rcases w with ⟨j, w⟩
    change w.asIdeal ∣ ((unitaryAtom q ⟨i, v⟩) j).val at h
    by_cases he : j = i
    · subst j
      rw [unitary_atom_same q hs hv hp] at h
      have he' : w = v := HeightOneSpectrum.ext ((prime_dvd_prime_iff_eq w.prime v.prime).mp h)
      rw [he']
    · rw [unitary_atom_ne q ⟨i, v⟩ he] at h
      exact (w.prime.not_unit (isUnit_of_dvd_one h)).elim
  · rintro rfl
    unfold unitaryHits
    rw [unitary_atom_same q hs hv hp]

theorem unitary_hits_atom (w : UnitaryPlace K) (J : UnitaryTuple q) :
    unitaryHits q w (unitaryTimes q (unitaryAtom q v) J) ↔ w = v ∨ unitaryHits q w J := by
  rw [← unitary_hits_atom_iff q hs hv hp w]
  change w.2.asIdeal ∣ ((unitaryAtom q v) w.1).val * (J w.1).val ↔ _
  exact w.2.prime.dvd_mul

end Manin
