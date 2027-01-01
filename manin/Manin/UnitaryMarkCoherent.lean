import Manin.UnitaryMarkChoices
import Manin.UnitaryArtin

/-! §19. Choose the base place and all the labeled primes before selecting
the slots or sampling any marks. The same choice works across all rounds. -/

namespace Manin
open IsDedekindDomain NumberField
open scoped Classical nonZeroDivisors

variable {ι α : Type} {B : Type} [Field B] [NumberField B]
    {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)] [∀ i, Algebra B (K i)]
    {q : ∀ i, (Ideal (𝓞 (K i)))⁰} {S : Finset ℕ} {p : ℕ}

/-- One place of the base field and a prime above it in each labeled field.
The type `PrimeToIdeal` records coprimality to the corresponding modulus. -/
structure UnitaryMarking (B : Type) [Field B] [NumberField B] [∀ i, Algebra B (K i)]
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (S : Finset ℕ) (p : ℕ) where
  eligible : p.Prime ∧ p ∉ S
  base : HeightOneSpectrum (𝓞 B)
  base_over : base.asIdeal.LiesOver (Ideal.span {(p : ℤ)})
  base_norm : Ideal.absNorm base.asIdeal = p
  ideal : UnitaryTuple q
  over : ∀ i, (ideal i).val ∈ base.asIdeal.primesOver (𝓞 (K i))
  prime : ∀ i, Prime (ideal i).val
  norm : ∀ i, Ideal.absNorm (ideal i).val = p
  class_one : ∀ i, narrowClass (ideal i) = 1
  avoids : ∀ i, ¬ (ideal i).val ∣ (q i).val

/-- The place used by the marking measure has exactly the chosen prime ideal. -/
noncomputable def UnitaryMarking.place (d : UnitaryMarking B q S p) (i : ι) : UnitaryPlace K :=
  ⟨i, (d.ideal i).val, Ideal.isPrime_of_prime (d.prime i), (d.ideal i).property.1⟩

variable [Fintype ι]

theorem unitary_marking_place (d : UnitaryMarking B q S p) (i : ι) :
    d.place i ∈ unitaryLinearPlaces K p ∧
    (Ideal.span {(p : ℤ)}).inertiaDeg (d.place i).2.asIdeal = 1 := by
  have hv : d.place i ∈ unitaryPlaces K p := by
    apply unitary_mem_places.mpr
    apply (Nat.prime_dvd_prime_iff_eq (rationalPrimeBelow_prime (d.place i).2) d.eligible.1).mp
    exact (rationalPrimeBelow_dvd_absNorm (d.place i).2).trans (dvd_of_eq (d.norm i))
  have hn : unitaryPlaceNorm (d.place i) = p := d.norm i
  refine ⟨Finset.mem_filter.mpr ⟨hv, hn⟩, (Nat.pow_eq_self_iff d.eligible.1.one_lt).mp ?_⟩
  exact (unitary_place_norm d.eligible.1 hv).symm.trans hn

/-- The selected coordinate of the atom used in simultaneous division is
the narrow class one ideal supplied by the marking. -/
theorem unitary_marking_atom (hs : ∀ i, UnitaryRaySupport (q i) S)
    (d : UnitaryMarking B q S p) (i : ι) :
    unitaryAtom q (d.place i) i = d.ideal i := by
  have hv := (Finset.mem_filter.mp (unitary_marking_place d i).1).1
  exact Subtype.ext (unitary_atom_same q hs hv d.eligible.2)

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

/-- Fix the choices on the entire eligible set, so overlapping uses of a
prime at different scales have the same base place and the same labeled ideals. -/
noncomputable def unitaryMarkingChoice (B : Type) [Field B] [NumberField B]
    [Algebra B E] [∀ i, Algebra B (K i)]
    (R : ι → Type) [∀ i, Field (R i)] [∀ i, NumberField (R i)]
    [∀ i, Algebra (K i) (R i)] [∀ i, Algebra (R i) E]
    (h : ∀ i, UnitaryArtin (q i) (R i)) (hs : ∀ i, UnitaryRaySupport (q i) S)
    (p : ℕ) (hp : p ∈ unitarySplit E \ (S : Set ℕ)) : UnitaryMarking B q S p := by
  let H := unitary_marking_primes B K R q h hs hp.1 hp.2
  let v := Classical.choose H
  have hv := Classical.choose_spec H
  let I := Classical.choose hv.2.2
  have hI := Classical.choose_spec hv.2.2
  exact ⟨⟨hp.1.1, hp.2⟩, v, hv.1, hv.2.1, I, fun i ↦ (hI i).1, fun i ↦ (hI i).2.1,
    fun i ↦ (hI i).2.2.1, fun i ↦ (hI i).2.2.2,
    fun i hd ↦ (hI i).2.1.not_unit ((I i).property.2.isUnit_of_dvd hd)⟩

/-- Restrict a single choice to the disjoint slots, including repeated labels. -/
theorem unitary_mark_coherent [Fintype α] {N : ℕ} {block : α → ℕ}
    [Algebra B E] (R : ι → Type) [∀ i, Field (R i)] [∀ i, NumberField (R i)]
    [∀ i, Algebra (K i) (R i)] [∀ i, Algebra (R i) E]
    (h : ∀ i, UnitaryArtin (q i) (R i)) (hs : ∀ i, UnitaryRaySupport (q i) S)
    (w : UnitaryFixed E S N block) (label : α → ι)
    {L s : ℝ} (hL : 0 < L) (hs' : 0 < s) (m : ℕ) :
    ∃ W : UnitaryMarkWindows K S (Fin m × α),
      W.label = (fun a ↦ label a.2) ∧
      W.window = (fun a ↦ unitaryFixedSlot w L (s*(1+unitaryScaleBeta N/2)^a.1.val) a.2) ∧
      ∀ a (p : ↥(W.window a)), ∃ hp,
        W.place a p = (unitaryMarkingChoice (E := E) B R h hs p.val hp).place (W.label a) := by
  let pick := unitaryMarkingChoice (E := E) B R h hs
  let A := fun a : Fin m × α ↦ unitaryFixedSlot w L (s*(1+unitaryScaleBeta N/2)^a.1.val) a.2
  have hp (a : Fin m × α) (p : ↥(A a)) : p.val ∈ unitarySplit E \ (S : Set ℕ) :=
    (unitary_slot_bounds p.property).1
  let v := fun a (p : ↥(A a)) ↦ (pick p.val (hp a p)).place (label a.2)
  refine ⟨⟨fun a ↦ label a.2, A, ?_, ?_, v, ?_, fun _ _ ↦ rfl⟩, rfl, rfl,
    fun a p ↦ ⟨hp a p, rfl⟩⟩
  · exact fun a p h ↦ (pick p (hp a ⟨p,h⟩)).eligible
  · intro a b h
    apply w.separate L s hL hs'
    intro e
    exact h (Prod.ext (Fin.ext (congrArg Prod.snd e)) (congrArg Prod.fst e))
  · exact fun a p ↦ (unitary_marking_place (pick p.val (hp a p)) (label a.2)).1

omit [IsGalois ℚ E] in
/-- The rational-prime indexing used in simultaneous division agrees with
the original choice at each selected slot. -/
theorem unitary_mark_coherent_at [Fintype α]
    (pick : ∀ p ∈ unitarySplit E \ (S : Set ℕ), UnitaryMarking B q S p)
    (W : UnitaryMarkWindows K S α)
    (hW : ∀ a (p : ↥(W.window a)), ∃ hp, W.place a p = (pick p.val hp).place (W.label a))
    (x : UnitaryMarkChoice W) (a : α) :
    ∃ hp, unitaryMarkPlaces W x ⟨(x a).val, (unitary_mem_mark_primes W x).mpr ⟨a,rfl⟩⟩ =
      (pick (x a).val hp).place (W.label a) := by
  rw [unitary_mark_place_at]
  exact hW a (x a)

end Manin
