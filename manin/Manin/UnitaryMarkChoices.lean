import Manin.UnitaryEnlarged
import Manin.UnitaryFixed

/-! Lemma 19.2. A window has a fixed label and a fixed place over each of its
eligible primes. Different windows can use the same coordinate, and different
coordinates can use the same field. -/

namespace Manin
open NumberField
open scoped Classical nonZeroDivisors

variable {ι α : Type} [Fintype ι] {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    {S : Finset ℕ}

structure UnitaryMarkWindows (K : ι → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (S : Finset ℕ) (α : Type) where
  label : α → ι
  window : α → Finset ℕ
  eligible : ∀ a p, p ∈ window a → p.Prime ∧ p ∉ S
  separate : ∀ a b, a ≠ b → Disjoint (window a) (window b)
  place : ∀ a, ↥(window a) → UnitaryPlace K
  linear : ∀ a p, place a p ∈ unitaryLinearPlaces K p.val
  labeled : ∀ a p, (place a p).1 = label a

/-- A completely split prime in the common extension gives a degree-one
place at each requested coordinate. -/
theorem unitary_mark_place_choice {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    [∀ i, Algebra (K i) E] {p : ℕ} (hp : p ∈ unitarySplit E) (i : ι) :
    ∃ v ∈ unitaryLinearPlaces K p, v.1 = i := by
  obtain ⟨v, _, hn⟩ := unitary_base_choice hp.1
    (unitary_fiber_below (K := K i) hp.1 (unitary_split_fiber hp))
  refine ⟨⟨i,v⟩, Finset.mem_filter.mpr ⟨unitary_mem_places.mpr ?_,hn⟩, rfl⟩
  apply (Nat.prime_dvd_prime_iff_eq (rationalPrimeBelow_prime v) hp.1).mp
  rw [← hn]
  exact rationalPrimeBelow_dvd_absNorm v

/-- Use the same slots and the same excluded set as the fixed grid. The
place choices are made once, before the ideal tuple or marks are sampled. -/
theorem unitary_mark_fixed [Fintype α] {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    [∀ i, Algebra (K i) E] {N : ℕ} {block : α → ℕ}
    (w : UnitaryFixed E S N block) (label : α → ι)
    {L s : ℝ} (hL : 0 < L) (hs : 0 < s) (m : ℕ) :
    ∃ W : UnitaryMarkWindows K S (Fin m × α),
      W.label = (fun a ↦ label a.2) ∧
      W.window = (fun a ↦ unitaryFixedSlot w L (s*(1+unitaryScaleBeta N/2)^a.1.val) a.2) := by
  let A := fun a : Fin m × α ↦ unitaryFixedSlot w L (s*(1+unitaryScaleBeta N/2)^a.1.val) a.2
  have hp (a : Fin m × α) (p : ↥(A a)) :
      p.val ∈ unitarySplit E ∧ p.val ∉ S := (unitary_slot_bounds p.property).1
  choose v hv hl using fun (a : Fin m × α) (p : ↥(A a)) ↦
    unitary_mark_place_choice (K := K) (hp a p).1 (label a.2)
  refine ⟨⟨fun a ↦ label a.2, A, ?_, ?_, v, hv, hl⟩, rfl, rfl⟩
  · intro a p h
    exact ⟨(hp a ⟨p,h⟩).1.1, (hp a ⟨p,h⟩).2⟩
  · intro a b h
    apply w.separate L s hL hs
    intro e
    exact h (Prod.ext (Fin.ext (congrArg Prod.snd e)) (congrArg Prod.fst e))

variable (w : UnitaryMarkWindows K S α)

abbrev UnitaryMarkChoice := ∀ a, ↥(w.window a)

theorem unitary_mark_injective (x : UnitaryMarkChoice w) :
    Function.Injective (fun a ↦ (x a).val) := by
  intro a b e
  by_contra h
  apply Finset.disjoint_left.mp (w.separate a b h) (x a).property
  change (x a).val = (x b).val at e
  rw [e]
  exact (x b).property

variable [Fintype α] (x : UnitaryMarkChoice w)

noncomputable def unitaryMarkPrimes : Finset ℕ :=
  Finset.univ.image fun a ↦ (x a).val

theorem unitary_mem_mark_primes {p : ℕ} :
    p ∈ unitaryMarkPrimes w x ↔ ∃ a, (x a).val = p := by
  simp [unitaryMarkPrimes]

theorem unitary_mark_primes_card : (unitaryMarkPrimes w x).card = Fintype.card α := by
  rw [unitaryMarkPrimes, Finset.card_image_of_injective _ (unitary_mark_injective w x),
    Finset.card_univ]

theorem unitary_mark_mass :
    unitaryMass (unitaryMarkPrimes w x) = ∑ a, ((x a).val : ℝ)⁻¹ := by
  rw [unitaryMass, unitaryMarkPrimes]
  exact Finset.sum_image (unitary_mark_injective w x).injOn

theorem unitary_mark_eligible : ∀ p ∈ unitaryMarkPrimes w x, p.Prime ∧ p ∉ S := by
  intro p hp
  obtain ⟨a, rfl⟩ := (unitary_mem_mark_primes w x).mp hp
  exact w.eligible a _ (x a).property

/-- Reindex the selected places by their distinct rational primes for
simultaneous division. -/
noncomputable def unitaryMarkPlaces (p : ↥(unitaryMarkPrimes w x)) : UnitaryPlace K :=
  let a := Classical.choose ((unitary_mem_mark_primes w x).mp p.property)
  w.place a (x a)

theorem unitary_mark_linear (p : ↥(unitaryMarkPrimes w x)) :
    unitaryMarkPlaces w x p ∈ unitaryLinearPlaces K p.val := by
  let a := Classical.choose ((unitary_mem_mark_primes w x).mp p.property)
  have ha : (x a).val = p.val := Classical.choose_spec ((unitary_mem_mark_primes w x).mp p.property)
  rw [← ha]
  exact w.linear a (x a)

theorem unitary_mark_place_at (a : α) :
    unitaryMarkPlaces w x ⟨(x a).val, (unitary_mem_mark_primes w x).mpr ⟨a,rfl⟩⟩ =
      w.place a (x a) := by
  unfold unitaryMarkPlaces
  have ha := Classical.choose_spec ((unitary_mem_mark_primes w x).mp
    ((unitary_mem_mark_primes w x).mpr ⟨a,rfl⟩))
  exact congrArg (fun b ↦ w.place b (x b)) (unitary_mark_injective w x ha)

/-- Repeated labels contribute every selected prime to the same denominator. -/
theorem unitary_mark_scale (q : ∀ i, (Ideal (𝓞 (K i)))⁰)
    (hs : ∀ i, UnitaryRaySupport (q i) S) (w : UnitaryMarkWindows K S α)
    (x : UnitaryMarkChoice w) (X : ι → ℝ) :
    unitaryDivScale q (unitaryPrescription q (unitaryMarkPlaces w x)) X =
      unitaryEndpointScale w.label (fun a ↦ ((x a).val : ℝ)) X := by
  rw [unitary_prescription_scale q hs (unitary_mark_eligible w x) _ (unitary_mark_linear w x)]
  funext i
  unfold unitaryEndpointScale
  congr 1
  symm
  refine Finset.prod_bij (fun a _ ↦ ⟨(x a).val, (unitary_mem_mark_primes w x).mpr ⟨a,rfl⟩⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ he ↦
      unitary_mark_injective w x (congrArg Subtype.val he)) ?_ ?_
  · intro p _
    obtain ⟨a, ha⟩ := (unitary_mem_mark_primes w x).mp p.property
    exact ⟨a, Finset.mem_univ _, Subtype.ext ha⟩
  · intro a _
    dsimp only
    rw [unitary_mark_place_at, w.labeled]

theorem unitary_mark_hits (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (w : UnitaryMarkWindows K S α)
    (x : UnitaryMarkChoice w) (J : UnitaryTuple q) :
    (∀ p, unitaryHits q (unitaryMarkPlaces w x p) J) ↔
      ∀ a, unitaryHits q (w.place a (x a)) J := by
  constructor
  · intro h a
    rw [← unitary_mark_place_at w x a]
    exact h _
  · intro h p
    unfold unitaryMarkPlaces
    exact h _

/-- Number of admissible marks in a window for a given tuple. -/
noncomputable def unitaryMarkN (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (w : UnitaryMarkWindows K S α)
    (J : UnitaryTuple q) (a : α) : ℕ :=
  (Finset.univ.filter fun p : ↥(w.window a) ↦ unitaryHits q (w.place a p) J).card

/-- Reciprocal mass of the full window. -/
noncomputable def unitaryMarkM (a : α) : ℝ := unitaryMass (w.window a)

omit [Fintype α] in
theorem unitary_mark_m_pos (a : α) (ha : (w.window a).Nonempty) : 0 < unitaryMarkM w a := by
  unfold unitaryMarkM unitaryMass
  refine Finset.sum_pos (fun p hp ↦ inv_pos.mpr ?_) ha
  exact Nat.cast_pos.mpr (w.eligible a p hp).1.pos

noncomputable def unitaryMarkChoices (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (w : UnitaryMarkWindows K S α)
    (J : UnitaryTuple q) : Finset (UnitaryMarkChoice w) :=
  Fintype.piFinset fun a ↦ Finset.univ.filter fun p ↦ unitaryHits q (w.place a p) J

theorem unitary_mem_mark_choices (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (w : UnitaryMarkWindows K S α)
    (J : UnitaryTuple q) (x : UnitaryMarkChoice w) :
    x ∈ unitaryMarkChoices q w J ↔ ∀ a, unitaryHits q (w.place a (x a)) J := by
  simp [unitaryMarkChoices, Fintype.mem_piFinset]

theorem unitary_mark_choices_card (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (w : UnitaryMarkWindows K S α)
    (J : UnitaryTuple q) :
    (unitaryMarkChoices q w J).card = ∏ a, unitaryMarkN q w J a :=
  Fintype.card_piFinset _

end Manin
