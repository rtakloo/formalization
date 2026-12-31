import Manin.UnitaryCollision
import Mathlib.Data.Nat.Squarefree

/-! §19. Divide simultaneously at distinct prescribed rational primes,
with one labeled place of norm p chosen over each p. -/

namespace Manin

open NumberField
open scoped Classical nonZeroDivisors

private theorem prescription_squarefree {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (n : ℕ) :
    Squarefree ((∏ p ∈ P, p) * n) ↔ Squarefree n ∧ ∀ p ∈ P, ¬ p ∣ n := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P h ih =>
    have h₁ := hp p (Finset.mem_insert_self _ _)
    have h₂ : ∀ r ∈ P, Nat.Prime r := fun r hr => hp r (Finset.mem_insert_of_mem hr)
    have hn : ¬ p ∣ ∏ r ∈ P, r := by
      rw [h₁.prime.dvd_finset_prod_iff]
      rintro ⟨r, hr, hd⟩
      exact h (((Nat.prime_dvd_prime_iff_eq h₁ (h₂ r hr)).mp hd).symm ▸ hr)
    rw [Finset.prod_insert h, mul_assoc, squarefree_mul_iff, h₁.prime.irreducible.isRelPrime_iff_not_dvd,
      h₁.dvd_mul, ih h₂, Finset.forall_mem_insert]
    exact ⟨fun a => ⟨a.2.2.1, fun e => a.1 (.inr e), a.2.2.2⟩,
      fun a => ⟨fun e => e.elim hn a.2.1, h₁.prime.squarefree, a.1, a.2.2⟩⟩

variable {ι : Type} {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ) {S P : Finset ℕ}

noncomputable def unitaryPrescription (v : ↥P → UnitaryPlace K) : UnitaryTuple q :=
  fun i => ⟨∏ p : P, ((unitaryAtom q (v p)) i).val,
    Finset.prod_ne_zero_iff.mpr fun p _ => ((unitaryAtom q (v p)) i).property.1,
    IsCoprime.prod_left fun p _ => ((unitaryAtom q (v p)) i).property.2⟩

variable [Fintype ι] (hs : ∀ i, UnitaryRaySupport (q i) S)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ∉ S)
    (v : ↥P → UnitaryPlace K) (hv : ∀ p, v p ∈ unitaryLinearPlaces K p.val)

include hs hp hv

theorem unitary_prescription_norm :
    unitaryTupleNorm q (unitaryPrescription q v) = ∏ p ∈ P, p := by
  simp only [unitaryTupleNorm, unitaryPrescription, map_prod]
  rw [Finset.prod_comm, ← Finset.prod_coe_sort P (fun p : ℕ => p)]
  apply Finset.prod_congr rfl
  intro p _
  obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp (hv p)
  exact (unitary_atom_norm q hs h₁ (hp _ p.property).2).trans h₂

theorem unitary_prescription_dvd (J : UnitaryTuple q) :
    (∀ i, (unitaryPrescription q v i).val ∣ (J i).val) ↔ ∀ p, unitaryHits q (v p) J := by
  have ha (p : P) := (Finset.mem_filter.mp (hv p)).1
  constructor
  · intro h p
    apply (unitary_atom_dvd q hs (ha p) (hp _ p.property).2 J).mp
    exact fun i => (Finset.dvd_prod_of_mem
      (fun r : P => ((unitaryAtom q (v r)) i).val) (Finset.mem_univ p)).trans (h i)
  · intro h i
    change (∏ p : P, ((unitaryAtom q (v p)) i).val) ∣ (J i).val
    refine Fintype.prod_dvd_of_isRelPrime ?_ fun p =>
      (unitary_atom_dvd q hs (ha p) (hp _ p.property).2 J).mpr (h p) i
    intro p r hne
    change IsRelPrime ((unitaryAtom q (v p)) i).val ((unitaryAtom q (v r)) i).val
    by_cases hi : i = (v p).1
    · subst i
      rw [unitary_atom_same q hs (ha p) (hp _ p.property).2]
      apply (v p).2.prime.irreducible.isRelPrime_iff_not_dvd.mpr
      intro hd
      have he : v p = v r := (unitary_hits_atom_iff q hs (ha r) (hp _ r.property).2 (v p)).mp hd
      apply hne
      apply Subtype.ext
      exact (Finset.mem_filter.mp (hv p)).2.symm.trans
        ((congrArg unitaryPlaceNorm he).trans (Finset.mem_filter.mp (hv r)).2)
    · rw [unitary_atom_ne q (v p) hi]
      exact isRelPrime_one_left

theorem unitary_prescription_free (M : UnitaryTuple q) :
    Squarefree (unitaryTupleNorm q (unitaryTimes q (unitaryPrescription q v) M)) ↔
      Squarefree (unitaryTupleNorm q M) ∧ ∀ p ∈ P, ¬ p ∣ unitaryTupleNorm q M := by
  rw [unitary_times_norm, unitary_prescription_norm q hs hp v hv]
  exact prescription_squarefree (fun p h => (hp p h).1) _

theorem unitary_prescription :
    ∃ D : UnitaryTuple q, unitaryTupleNorm q D = (∏ p ∈ P, p) ∧
      (∀ J : UnitaryTuple q, (∀ i, (D i).val ∣ (J i).val) ↔ ∀ p, unitaryHits q (v p) J) ∧
      ∀ M, Squarefree (unitaryTupleNorm q (unitaryTimes q D M)) ↔
        Squarefree (unitaryTupleNorm q M) ∧ ∀ p ∈ P, ¬ p ∣ unitaryTupleNorm q M :=
  ⟨unitaryPrescription q v, unitary_prescription_norm q hs hp v hv,
    unitary_prescription_dvd q hs hp v hv, unitary_prescription_free q hs hp v hv⟩

theorem unitary_prescription_population (c : UnitaryLabels q) (X : ι → ℝ) :
    unitaryPopulation q I (fun J => (∀ p, unitaryHits q (v p) J) ∧
      Squarefree (unitaryTupleNorm q J)) c X =
    unitaryPopulation q I (fun M => Squarefree (unitaryTupleNorm q M) ∧
      ∀ p ∈ P, ¬ p ∣ unitaryTupleNorm q M)
      (unitaryDivClass q (unitaryPrescription q v) c)
      (unitaryDivScale q (unitaryPrescription q v) X) := by
  have h := unitary_population_division q I (unitaryPrescription q v)
    (fun J => Squarefree (unitaryTupleNorm q J)) c X
  simpa only [unitary_prescription_dvd q hs hp v hv, unitary_prescription_free q hs hp v hv] using h

end Manin
