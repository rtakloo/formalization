import Manin.UnitaryContactParam
import Manin.UnitaryMarkDiagonal

/-! Provisional A121. arXiv:2612.37749v1, §§21 and 33, lines 5691–5700,
5824–5837, 7767–7779 and 7792–7796. The conditional weights at a labelled
place are supplied separately. The same finite product gives the depth law
of each tuple and the joint law of all deletions. Realization by contact
cosets and the depth of the resulting frames remain geometric inputs. -/

namespace Manin

open NumberField Real
open scoped Classical nonZeroDivisors

/-- A finite probability distribution at each labelled place. The mass of a
coset may depend on the coset as well as the place. -/
structure UnitaryPlaceWeights {β : Type} (A : β → Type) [∀ b, Fintype (A b)] where
  weight : ∀ b, A b → ℝ
  nonneg : ∀ b a, 0 ≤ weight b a
  total : ∀ b, ∑ a, weight b a = 1

section Product

variable {β : Type} {A : β → Type}

/-- Restrict a realization to a smaller set of labelled places. -/
noncomputable def unitaryRestrictSample {T U : Finset β} (h : U ⊆ T) (y : ∀ b : ↥T, A b.val) :
    ∀ b : ↥U, A b.val :=
  fun b ↦ y ⟨b.val, h b.property⟩

variable [∀ b, Fintype (A b)] (w : UnitaryPlaceWeights A)

private theorem product_total {γ : Type} [Fintype γ] [DecidableEq γ] (f : γ → β) :
    (∑ y : ∀ i, A (f i), ∏ i, w.weight (f i) (y i)) = 1 := by
  rw [← Fintype.prod_sum (fun i ↦ w.weight (f i))]
  simp [w.total]

/-- Integrating a function of the retained coordinates against the full
product gives its integral against the product on those coordinates. -/
theorem unitary_restrict_sample_sum [DecidableEq β] {T U : Finset β} (h : U ⊆ T)
    (F : (∀ b : ↥U, A b.val) → ℝ) :
    (∑ y : ∀ b : ↥T, A b.val,
      F (unitaryRestrictSample (A := A) h y) * ∏ b, w.weight b.val (y b)) =
    ∑ x : ∀ b : ↥U, A b.val, F x * ∏ b, w.weight b.val (x b) := by
  let p : ↥T → Prop := fun b ↦ b.val ∈ U
  let e : {b : ↥T // p b} ≃ ↥U := Equiv.subtypeSubtypeEquivSubtype (fun hb ↦ h hb)
  let a := Equiv.piCongrLeft (fun b : ↥U ↦ A b.val) e
  let r := Equiv.piEquivPiSubtypeProd p (fun b ↦ A b.val)
  let g := r.trans (Equiv.prodCongr a (Equiv.refl _))
  let W (z : ∀ b : {b : ↥T // ¬p b}, A b.val.val) :=
    ∏ b, w.weight b.val.val (z b)
  calc
    _ = ∑ x : (∀ b : ↥U, A b.val) × (∀ b : {b : ↥T // ¬p b}, A b.val.val),
          (F x.1 * ∏ b, w.weight b.val (x.1 b)) * W x.2 := by
      refine Fintype.sum_equiv g _ _ fun y ↦ ?_
      have hr : (g y).1 = unitaryRestrictSample (A := A) h y := by
        funext b
        let i : {b : ↥T // p b} := ⟨⟨b.val, h b.property⟩, b.property⟩
        exact Equiv.piCongrLeft_apply_apply (fun b : ↥U ↦ A b.val) e (r y).1 i
      have hw : (∏ b : ↥U, w.weight b.val ((g y).1 b)) =
          ∏ b : {b : ↥T // p b}, w.weight b.val.val (y b.val) := by
        rw [hr]
        exact (Fintype.prod_equiv e (fun b ↦ w.weight b.val.val (y b.val))
          (fun b ↦ w.weight b.val (unitaryRestrictSample (A := A) h y b)) fun _ ↦ rfl).symm
      rw [hw, hr, mul_assoc]
      exact congrArg (F (unitaryRestrictSample (A := A) h y) * ·)
        (Fintype.prod_subtype_mul_prod_subtype p (fun b ↦ w.weight b.val (y b))).symm
    _ = ∑ x : ∀ b : ↥U, A b.val, F x * ∏ b, w.weight b.val (x b) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hw : ∑ z, W z = 1 := product_total w (fun b : {b : ↥T // ¬p b} ↦ b.val.val)
      dsimp only
      rw [← Finset.mul_sum, hw, mul_one]

private theorem restricted_tail [DecidableEq β] {T U : Finset β} (h : U ⊆ T)
    (depth : (∀ b : ↥U, A b.val) → ℝ) (t : ℝ) :
    (∑ y : ∀ b : ↥T, A b.val,
      if t < depth (unitaryRestrictSample h y) then ∏ b, w.weight b.val (y b) else 0) =
    ∑ x : ∀ b : ↥U, A b.val, if t < depth x then ∏ b, w.weight b.val (x b) else 0 := by
  simpa only [ite_mul, one_mul, zero_mul] using
    unitary_restrict_sample_sum w h (fun x ↦ if t < depth x then (1 : ℝ) else 0)

end Product

variable {ι α : Type} [Fintype ι] [Fintype α] {K : ι → Type}
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] {S : Finset ℕ}
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (hs : ∀ i, UnitaryRaySupport (q i) S)

include hs

/-- The active coordinates are the labelled places of the unique contact
prescription. The empty fallback extends the law to tuples outside the box. -/
noncomputable def unitaryActiveContacts (J : UnitaryTuple q) : Finset (UnitaryPlace K) :=
  if hf : unitaryFree q J then
    Finset.univ.image (unitary_contact_parameter q hs J hf rfl
      (unitary_contact_support q hs J hf)).exists.choose
  else ∅

/-- On a squarefree tuple a coordinate is active exactly when it is the
labelled hit at a prime of the tuple norm. -/
theorem unitary_active_contacts (J : UnitaryTuple q) (hf : unitaryFree q J)
    (v : UnitaryPlace K) :
    v ∈ unitaryActiveContacts q hs J ↔ ∃ p ∈ (unitaryTupleNorm q J).primeFactors,
      v ∈ unitaryLinearPlaces K p ∧ unitaryHits q v J := by
  let T := (unitaryTupleNorm q J).primeFactors
  have hsup := unitary_contact_support q hs J hf
  let a := (unitary_contact_parameter q hs J hf rfl hsup).exists.choose
  have ha : (∀ p : ↥T, a p ∈ unitaryLinearPlaces K p.val) ∧
      unitaryPrescription q a = J :=
    (unitary_contact_parameter q hs J hf rfl hsup).exists.choose_spec
  have hp : ∀ p ∈ T, p.Prime ∧ p ∉ S := fun p h ↦ ⟨(hsup p h).1, (hsup p h).2.1⟩
  have hh := (unitary_prescription_dvd q hs hp a ha.1 J).mp (fun i ↦ by rw [ha.2])
  rw [unitaryActiveContacts, dif_pos hf, Finset.mem_image]
  constructor
  · rintro ⟨p, _, rfl⟩
    exact ⟨p.val, p.property, ha.1 p, hh p⟩
  · rintro ⟨p, h, hv, hvJ⟩
    have hn := Nat.squarefree_iff_prime_squarefree.mp hf p (hp p h).1
    rw [← pow_two] at hn
    have hu := unitary_unique_hit q hs (hp p h).1 (hp p h).2 J hn
      (Nat.dvd_of_mem_primeFactors h)
    exact ⟨⟨p, h⟩, Finset.mem_univ _,
      hu.unique ⟨ha.1 ⟨p, h⟩, hh ⟨p, h⟩⟩ ⟨hv, hvJ⟩⟩

/-- Division by a list of hitting marks removes exactly the coordinates
above their rational primes, including when the list is empty. -/
theorem unitary_mark_deleted_contacts (V : UnitaryMarkWindows K S α)
    (J : UnitaryTuple q) (hf : unitaryFree q J) (z : UnitaryMarkChoice V)
    (hz : ∀ a, unitaryHits q (V.place a (z a)) J) :
    ∃! M, unitaryTimes q (unitaryMarkDivisor q V z) M = J ∧
      unitaryFree q M ∧
      unitaryActiveContacts q hs M =
        (unitaryActiveContacts q hs J).filter
          (fun v ↦ unitaryPlaceNorm v ∉ unitaryMarkPrimes V z) := by
  have hd := (unitary_prescription_dvd q hs (unitary_mark_eligible V z) _
    (unitary_mark_linear V z) J).mpr ((unitary_mark_hits q V z J).mpr hz)
  obtain ⟨M, hM⟩ := (unitary_times_exists q _ J).mp hd
  have hr := (unitary_prescription_free q hs (unitary_mark_eligible V z) _
    (unitary_mark_linear V z) M).mp (hM.symm ▸ hf)
  refine ⟨M, ⟨hM, hr.1, ?_⟩, fun _ h ↦ unitary_times_inj q _ (h.1.trans hM.symm)⟩
  have hnorm : unitaryTupleNorm q J =
      (∏ p ∈ unitaryMarkPrimes V z, p) * unitaryTupleNorm q M := by
    rw [← hM, unitary_times_norm]
    exact congrArg (· * unitaryTupleNorm q M) (unitary_mark_divisor_norm q V hs z)
  ext v
  rw [Finset.mem_filter, unitary_active_contacts q hs M hr.1, unitary_active_contacts q hs J hf]
  constructor
  · rintro ⟨p, hp, hv, hm⟩
    have hn := (Finset.mem_filter.mp hv).2
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hdiv : unitaryTupleNorm q M ∣ unitaryTupleNorm q J := by
      rw [hnorm]
      exact dvd_mul_left _ _
    refine ⟨⟨p, Nat.primeFactors_mono hdiv (unitary_tuple_norm_pos q J).ne' hp, hv, ?_⟩, ?_⟩
    · rw [← hM]
      exact dvd_mul_of_dvd_right hm _
    · rw [hn]
      exact fun h ↦ hr.2 p h hdvd
  · rintro ⟨⟨p, hp, hv, hj⟩, hn⟩
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hnot : p ∉ unitaryMarkPrimes V z := by
      rwa [(Finset.mem_filter.mp hv).2] at hn
    have hpM : p ∈ (unitaryTupleNorm q M).primeFactors := by
      have hpJ := hp
      rw [hnorm, Nat.primeFactors_mul (Finset.prod_ne_zero_iff.mpr fun r h ↦
        (unitary_mark_eligible V z r h).1.ne_zero) (unitary_tuple_norm_pos q M).ne',
        Nat.primeFactors_prod (fun r h ↦ (unitary_mark_eligible V z r h).1)] at hpJ
      exact (Finset.mem_union.mp hpJ).resolve_left hnot
    obtain ⟨u, hu, hm⟩ := (unitary_contact_support q hs M hr.1 p hpM).2.2
    have hn' := Nat.squarefree_iff_prime_squarefree.mp hf p hprime
    rw [← pow_two] at hn'
    have huJ : unitaryHits q u J := by
      rw [← hM]
      exact dvd_mul_of_dvd_right hm _
    have he := (unitary_unique_hit q hs hprime
      (unitary_contact_support q hs J hf p hp).2.1 J hn'
      (Nat.dvd_of_mem_primeFactors hp)).unique ⟨hv, hj⟩ ⟨hu, huJ⟩
    exact ⟨p, hpM, hv, he.symm ▸ hm⟩

variable {A : UnitaryPlace K → Type} [∀ b, Fintype (A b)] (w : UnitaryPlaceWeights A)
    (depth : ∀ J : UnitaryTuple q, (∀ b : ↥(unitaryActiveContacts q hs J), A b.val) → ℝ)

/-- The depth of a frame is evaluated using the finite product of its
conditional contact distributions. -/
noncomputable def unitaryContactDepthLaw : UnitaryDepthLaw (UnitaryTuple q) where
  Ω J := ∀ b : ↥(unitaryActiveContacts q hs J), A b.val
  support _ := Finset.univ
  weight _ y := ∏ b, w.weight b.val (y b)
  depth := depth
  nonneg _ y := Finset.prod_nonneg fun b _ ↦ w.nonneg b.val (y b)
  total J := product_total w (fun b : ↥(unitaryActiveContacts q hs J) ↦ b.val)

variable {m : ℕ} (V : UnitaryMarkWindows K S (Fin m × α))

/-- Evaluate the depth on the residual tuple with the retained contact samples. -/
noncomputable def unitaryDeletionDepth (P : Fin m × α → Prop)
    (z : UnitaryMarkChoice V) (J : UnitaryTuple q)
    (y : ∀ b : ↥(unitaryActiveContacts q hs J), A b.val) : ℝ :=
  let U := unitaryMarkSlice V P
  let x : UnitaryMarkChoice U := fun a ↦ z a.val
  if h : ∃ M, unitaryTimes q (unitaryMarkDivisor q U x) M = J ∧
      unitaryActiveContacts q hs M ⊆ unitaryActiveContacts q hs J then
    depth h.choose (unitaryRestrictSample (A := A) h.choose_spec.2 y)
  else 0

/-- Sample the original tuple once. For each deletion, use its residual
tuple and the restriction of the same sample to the retained places.
The zero fallback is outside the marked squarefree box. -/
noncomputable def unitaryContactJointLaw : UnitaryInitialJointLaw q V where
  Ω _ J := ∀ b : ↥(unitaryActiveContacts q hs J), A b.val
  support _ _ := Finset.univ
  weight _ _ y := ∏ b, w.weight b.val (y b)
  depth z J y D := unitaryDeletionDepth q hs depth V (fun a ↦ a ∈ D) z J y
  nonneg _ _ y := Finset.prod_nonneg fun b _ ↦ w.nonneg b.val (y b)
  total _ J := product_total w (fun b : ↥(unitaryActiveContacts q hs J) ↦ b.val)

omit hs in
private theorem hit_test_of_times (U : UnitaryMarkWindows K S α) (x : UnitaryMarkChoice U)
    (F : UnitaryTuple q → ℝ) (J M : UnitaryTuple q)
    (h : unitaryTimes q (unitaryMarkDivisor q U x) M = J) :
    unitaryHitTest q U x F J = F M := by
  unfold unitaryHitTest
  split
  · rename_i h'
    exact congrArg F (unitary_times_inj q (unitaryMarkDivisor q U x) (h'.choose_spec.trans h.symm))
  · rename_i hn
    exact (hn ⟨M, h⟩).elim

omit hs in
private theorem initial_depth_hit_of_times (law : UnitaryDepthLaw (UnitaryTuple q))
    (t : ℝ) (P : Fin m × α → Prop) (z : UnitaryMarkChoice V)
    (J M : UnitaryTuple q)
    (h : unitaryTimes q (unitaryMarkDivisor q (unitaryMarkSlice V P) (fun a ↦ z a.val)) M = J) :
    unitaryInitialDepthHit q V law t P z J = unitaryDepthTest law t M :=
  hit_test_of_times q (unitaryMarkSlice V P) (fun a ↦ z a.val) (unitaryDepthTest law t) J M h

private theorem deletion_tail (J : UnitaryTuple q) (hf : unitaryFree q J)
    (z : UnitaryMarkChoice V) (hz : z ∈ unitaryMarkChoices q V J)
    (P : Fin m × α → Prop) (t : ℝ) :
    (∑ y : ∀ b : ↥(unitaryActiveContacts q hs J), A b.val,
      if t < unitaryDeletionDepth q hs depth V P z J y then ∏ b, w.weight b.val (y b) else 0) =
      unitaryInitialDepthHit q V (unitaryContactDepthLaw q hs w depth) t P z J := by
  let U := unitaryMarkSlice V P
  let x : UnitaryMarkChoice U := fun a ↦ z a.val
  obtain ⟨M, ⟨hM, _, hactive⟩, _⟩ := unitary_mark_deleted_contacts q hs U J hf x
    (fun a ↦ (unitary_mem_mark_choices q V J z).mp hz a.val)
  have h : ∃ M, unitaryTimes q (unitaryMarkDivisor q U x) M = J ∧
      unitaryActiveContacts q hs M ⊆ unitaryActiveContacts q hs J :=
    ⟨M, hM, hactive.symm ▸ Finset.filter_subset _ _⟩
  have he : unitaryInitialDepthHit q V (unitaryContactDepthLaw q hs w depth) t
      P z J = unitaryDepthTest (unitaryContactDepthLaw q hs w depth) t h.choose :=
    initial_depth_hit_of_times q V (unitaryContactDepthLaw q hs w depth) t P z
      J h.choose h.choose_spec.1
  rw [he]
  have hy (y : ∀ b : ↥(unitaryActiveContacts q hs J), A b.val) :
      unitaryDeletionDepth q hs depth V P z J y =
        depth h.choose (unitaryRestrictSample (A := A) h.choose_spec.2 y) := by
    dsimp only [unitaryDeletionDepth]
    split
    · rfl
    · rename_i hn
      exact (hn h).elim
  refine Eq.trans ?_ (restricted_tail w h.choose_spec.2 (depth h.choose) t)
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hy]

/-- The strict tail on the common sample is the residual depth test for
every deletion, with no restriction on its size or the threshold. -/
theorem unitary_mark_contact_tail (J : UnitaryTuple q) (hf : unitaryFree q J)
    (z : UnitaryMarkChoice V) (hz : z ∈ unitaryMarkChoices q V J)
    (D : Finset (Fin m × α)) (t : ℝ) :
    let joint := unitaryContactJointLaw q hs w depth V
    (∑ y ∈ joint.support z J, if t < joint.depth z J y D then joint.weight z J y else 0) =
      unitaryInitialDepthHit q V (unitaryContactDepthLaw q hs w depth) t
        (fun a ↦ a ∈ D) z J := by
  exact deletion_tail q hs w depth V J hf z hz (fun a ↦ a ∈ D) t

variable (I : ι → Set ℝ) (c : UnitaryLabels q) (X : ι → ℝ)

/-- All of the marginals required by the initial union bound come from
the one product distribution on each marked tuple. -/
theorem unitary_mark_contact_marginals (d : ℕ) (t : ℝ) :
    UnitaryInitialMarginals q I V c X (unitaryContactJointLaw q hs w depth V)
      (unitaryContactDepthLaw q hs w depth) d t := by
  intro J hJ z hz D _
  exact unitary_mark_contact_tail q hs w depth V J (Finset.mem_filter.mp hJ).2 z hz D t

/-- Apply the initial complement estimate with the product law, given
the half-depth bounds for the divided slices. -/
theorem unitary_mark_contact_complement (d : ℕ) {L s ε : ℝ} (hL : 0 ≤ L) (he : 0 ≤ ε)
    (htail : ∀ D : Fin m × α → Prop,
      unitaryMarkedMeasure q I V c X (fun z ↦
        unitaryHitTest q (unitaryMarkSlice V D) (fun a ↦ z a.val)
          (unitaryDepthTest (unitaryContactDepthLaw q hs w depth) (L * exp (-s) / 2))) ≤ ε) :
    unitaryMarkedMeasure q I V c X
      (unitaryInitialBad q V (unitaryContactJointLaw q hs w depth V) d (L * exp (-s))) ≤
      2 ^ (d * Fintype.card α) * ε :=
  unitary_mark_initial_complement q I V c X _ _ d hL he
    (unitary_mark_contact_marginals q hs w depth V I c X d _) htail

end Manin
