import Manin.UnitaryMarkFinalException

/-! Provisional A125. §§32, 34, v1 lines 7383–7398, 7420–7429 and 7862–7870.
The full contact product is split at a single slot. The comparison on the
restricted product is an input at each fixed background realization. -/

namespace Manin

open NumberField Real Filter Topology
open scoped Classical nonZeroDivisors

variable {ι α κ : Type} [Fintype ι] [Fintype α] [Fintype κ]
    {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    {S : Finset ℕ} (W : UnitaryMarkWindows K S α)
    {β : UnitaryPlace K → Type} [∀ b, Fintype (β b)] (w : UnitaryPlaceWeights β)

/-- A prime at each slot together with a coset of the chosen labelled place.
The slots, even with equal labels, have disjoint prime windows. -/
abbrev UnitaryFinalSample (β : UnitaryPlace K → Type) :=
  ∀ a, Σ p : ↥(W.window a), β (W.place a p)

abbrev UnitaryFinalOrdinary (β : UnitaryPlace K → Type) (last : α) :=
  ∀ a : {a // a ≠ last}, Σ p : ↥(W.window a.val), β (W.place a.val p)

noncomputable def unitaryFinalSplit (last : α) :
    UnitaryFinalSample W β ≃
      (Σ p : ↥(W.window last), β (W.place last p)) × UnitaryFinalOrdinary W β last :=
  Equiv.piSplitAt last (fun a ↦ Σ p : ↥(W.window a), β (W.place a p))

noncomputable def unitaryFinalLocal (U : α → Finset ℕ) (a : α)
    (s : Σ p : ↥(W.window a), β (W.place a p)) : ℝ :=
  unitaryContactWeight (U a) s.1.val * w.weight _ s.2

noncomputable def unitaryFinalOrdinaryWeight (U : α → Finset ℕ) (last : α)
    (o : UnitaryFinalOrdinary W β last) : ℝ :=
  ∏ a, unitaryFinalLocal W w U a.val (o a)

/-- Extend the coset type off the window using a fixed place. The extension
has zero prime weight and the law on the window uses the given place. -/
noncomputable def unitaryFinalPlace (last : α) (p₀ : ↥(W.window last)) (p : ℕ) :
    UnitaryPlace K :=
  W.place last (if h : p ∈ W.window last then ⟨p, h⟩ else p₀)

theorem unitary_mark_final_lc (U : α → Finset ℕ) (last : α) (p₀ : ↥(W.window last))
    (hU : ∀ a, U a ⊆ W.window a ∧ (∑ p ∈ U a, unitaryContactWeight (U a) p) = 1 ∧
      ∀ p, 0 ≤ unitaryContactWeight (U a) p) :
    UnitaryFinalLastContact (Γ := fun p ↦ β (unitaryFinalPlace W last p₀ p)) (U last)
      (unitaryFinalOrdinaryWeight W w U last)
      (fun p ↦ w.weight (unitaryFinalPlace W last p₀ p))
      (fun o p v ↦ unitaryFinalOrdinaryWeight W w U last o *
        unitaryContactWeight (U last) p * w.weight (unitaryFinalPlace W last p₀ p) v) := by
  refine ⟨fun o ↦ Finset.prod_nonneg fun a _ ↦
    mul_nonneg ((hU a.val).2.2 _) (w.nonneg _ _), ?_,
    fun p _ ↦ ⟨w.nonneg _, w.total _, fun _ _ ↦ rfl⟩⟩
  unfold unitaryFinalOrdinaryWeight
  rw [← Fintype.prod_sum (fun a : {a // a ≠ last} ↦ unitaryFinalLocal W w U a.val)]
  refine Finset.prod_eq_one fun a _ ↦ ?_
  rw [Fintype.sum_sigma]
  simp only [unitaryFinalLocal, ← Finset.mul_sum, w.total, mul_one]
  rw [Finset.sum_coe_sort (W.window a.val) (unitaryContactWeight (U a.val))]
  refine (Finset.sum_subset (hU a.val).1 ?_).symm.trans (hU a.val).2.1
  intro p _ hp
  simp [unitaryContactWeight, hp]

/-- Reindex the full product before imposing any restriction. The empty
ordinary product has mass one. -/
theorem unitary_mark_final_split (U : α → Finset ℕ) (last : α)
    (G : UnitaryFinalSample W β → ℝ) :
    (∑ s : UnitaryFinalSample W β, (∏ a, unitaryFinalLocal W w U a (s a)) * G s) =
      ∑ o : UnitaryFinalOrdinary W β last, ∑ p : ↥(W.window last),
        ∑ v : β (W.place last p),
          (unitaryFinalOrdinaryWeight W w U last o * unitaryContactWeight (U last) p *
            w.weight (W.place last p) v) * G ((unitaryFinalSplit W last).symm (⟨p,v⟩, o)) := by
  let e := unitaryFinalSplit W (β := β) last
  let H (b : (Σ p : ↥(W.window last), β (W.place last p)) × UnitaryFinalOrdinary W β last) :=
    unitaryFinalOrdinaryWeight W w U last b.2 * unitaryFinalLocal W w U last b.1 * G (e.symm b)
  calc
    _ = ∑ b, H b := by
      refine Fintype.sum_equiv e _ _ fun s ↦ ?_
      unfold H
      rw [e.symm_apply_apply]
      congr 1
      let f := fun a ↦ unitaryFinalLocal W w U a (s a)
      change (∏ a, f a) = (∏ a : {a // a ≠ last}, f a.val) * f last
      rw [← Finset.prod_subtype (p := fun a ↦ a ≠ last) (Finset.univ.erase last) (by simp) f]
      exact (Finset.prod_erase_mul _ _ (Finset.mem_univ last)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      rw [Fintype.sum_sigma]
      simp only [H, unitaryFinalLocal, mul_assoc]
      rfl

/-- Regard the product as a prime choice followed by conditional samples. -/
noncomputable def unitaryFinalSampleEquiv :
    UnitaryFinalSample W β ≃ Σ x : UnitaryMarkChoice W, ∀ a, β (W.place a (x a)) where
  toFun s := ⟨fun a ↦ (s a).1, fun a ↦ (s a).2⟩
  invFun b a := ⟨b.1 a, b.2 a⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {δ : ℝ} (mesh : UnitaryMarkMesh κ δ) (r : UnitaryMarkCells W mesh)
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

/-- On an attained cell, extending the prime weights by zero off the
fibre introduces no extra contribution. -/
theorem unitary_mark_final_sample (y : UnitaryMarkChoice W)
    (he : ∀ a (p : ↥(W.window a)),
      p.val ∈ unitaryFinalCell E S mesh (r.base a p) (r.cell a p))
    (G : UnitaryFinalSample W β → ℝ) :
    let z := unitaryFinalIndex mesh W r y
    let U := fun a ↦ unitaryFinalCell E S mesh (z a).1 (z a).2
    (∑ s : UnitaryFinalSample W β, (∏ a, unitaryFinalLocal W w U a (s a)) * G s) =
      ∑ x ∈ unitaryFinalFibre mesh W r z, unitaryFinalPrimeWeight mesh W E z x *
        ∑ v : ∀ a, β (W.place a (x a)),
          (∏ a, w.weight _ (v a)) * G (fun a ↦ ⟨x a, v a⟩) := by
  intro z U
  let H (b : Σ x : UnitaryMarkChoice W, ∀ a, β (W.place a (x a))) :=
    unitaryFinalPrimeWeight mesh W E z b.1 * ((∏ a, w.weight _ (b.2 a)) *
      G (fun a ↦ ⟨b.1 a,b.2 a⟩))
  calc
    _ = ∑ b, H b := by
      refine Fintype.sum_equiv (unitaryFinalSampleEquiv W) _ _ fun s ↦ ?_
      simp only [H, unitaryFinalSampleEquiv, unitaryFinalLocal, Finset.prod_mul_distrib,
        mul_assoc]
      rfl
    _ = _ := by
      rw [Fintype.sum_sigma]
      refine (Finset.sum_subset (Finset.subset_univ
        (unitaryFinalFibre mesh W r z)) ?_).symm.trans ?_
      · intro x _ hx
        rw [unitary_mark_final_fibre mesh W r x y he] at hx
        obtain ⟨a, ha⟩ := not_forall.mp hx
        have hzero : unitaryFinalPrimeWeight mesh W E z x = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ a) (by
            simp [unitaryContactWeight, z, unitaryFinalIndex, ha])
        simp [H, hzero]
      · exact Finset.sum_congr rfl fun _ _ ↦ by simp only [H, Finset.mul_sum]

variable (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (hs : ∀ i, UnitaryRaySupport (q i) S)

abbrev UnitaryFinalBackground (β : UnitaryPlace K → Type) (J : UnitaryTuple q) :=
  ∀ b : ↥(unitaryActiveContacts q hs J), β b.val

noncomputable def unitaryFinalBackgroundWeight (J : UnitaryTuple q)
    (u : UnitaryFinalBackground q hs β J) : ℝ :=
  ∏ b, w.weight _ (u b)

include hs in
/-- On a collision-free restoration the active places are exactly the old
places and the selected slots. Their rational norms distinguish slots. -/
theorem unitary_mark_final_places (x : UnitaryMarkChoice W) (J : UnitaryTuple q)
    (hf : unitaryFree q J) (hc : ∀ p ∈ unitaryMarkPrimes W x, ¬ p ∣ unitaryTupleNorm q J) :
    let R := unitaryTimes q (unitaryMarkDivisor q W x) J
    ∃ e : ↥(unitaryActiveContacts q hs J) ⊕ α ≃ ↥(unitaryActiveContacts q hs R),
      (∀ b, (e (.inl b)).val = b.val) ∧ (∀ a, (e (.inr a)).val = W.place a (x a)) := by
  intro R
  have hr : unitaryFree q R :=
    (unitary_prescription_free q hs (unitary_mark_eligible W x) _
      (unitary_mark_linear W x) J).mpr ⟨hf, hc⟩
  have hh := (unitary_mark_hits q W x R).mp
    ((unitary_prescription_dvd q hs (unitary_mark_eligible W x) _
      (unitary_mark_linear W x) R).mp
        ((unitary_times_exists q (unitaryMarkDivisor q W x) R).mpr ⟨J,rfl⟩))
  obtain ⟨M, ⟨hM, _, hactive⟩, _⟩ := unitary_mark_deleted_contacts q hs W R hr x hh
  rw [unitary_times_inj q _ (hM.trans (show unitaryTimes q (unitaryMarkDivisor q W x) J = R
    from rfl).symm)] at hactive
  have hn (a : α) : unitaryPlaceNorm (W.place a (x a)) = (x a).val :=
    (Finset.mem_filter.mp (W.linear a (x a))).2
  have ha (a : α) : W.place a (x a) ∈ unitaryActiveContacts q hs R := by
    rw [unitary_active_contacts q hs R hr]
    refine ⟨(x a).val, ?_, W.linear a _, hh a⟩
    apply Nat.mem_primeFactors.mpr
    refine ⟨(W.eligible a _ (x a).property).1, ?_, (unitary_tuple_norm_pos q R).ne'⟩
    dsimp only [R]
    rw [unitary_times_norm, unitary_mark_divisor_norm q W hs]
    exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem id
      ((unitary_mem_mark_primes W x).mpr ⟨a,rfl⟩)) _
  have hb (b : ↥(unitaryActiveContacts q hs J)) :=
    Finset.mem_filter.mp (hactive ▸ b.property :
      b.val ∈ (unitaryActiveContacts q hs R).filter
        (fun v ↦ unitaryPlaceNorm v ∉ unitaryMarkPrimes W x))
  let f : ↥(unitaryActiveContacts q hs J) ⊕ α → ↥(unitaryActiveContacts q hs R) :=
    Sum.elim (fun b ↦ ⟨b.val, (hb b).1⟩) (fun a ↦ ⟨_, ha a⟩)
  have hinj : Function.Injective f := by
    intro b c e
    rcases b with b | a <;> rcases c with c | d
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun p ↦ p.val) e))
    · exact ((hb b).2 ((unitary_mem_mark_primes W x).mpr ⟨d,
        (hn d).symm.trans (congrArg unitaryPlaceNorm (congrArg Subtype.val e.symm))⟩)).elim
    · exact ((hb c).2 ((unitary_mem_mark_primes W x).mpr ⟨a,
        (hn a).symm.trans (congrArg unitaryPlaceNorm (congrArg Subtype.val e))⟩)).elim
    · exact congrArg Sum.inr (unitary_mark_injective W x
        ((hn a).symm.trans ((congrArg unitaryPlaceNorm (congrArg Subtype.val e)).trans (hn d))))
  have hsurj : Function.Surjective f := by
    intro b
    by_cases h : unitaryPlaceNorm b.val ∈ unitaryMarkPrimes W x
    · obtain ⟨a, he⟩ := (unitary_mem_mark_primes W x).mp h
      obtain ⟨p, hp, hv, hh'⟩ := (unitary_active_contacts q hs R hr b.val).mp b.property
      have hp' : (x a).val = p := he.trans (Finset.mem_filter.mp hv).2
      have hsq := Nat.squarefree_iff_prime_squarefree.mp hr p (Nat.prime_of_mem_primeFactors hp)
      rw [← pow_two] at hsq
      have hu := unitary_unique_hit q hs (Nat.prime_of_mem_primeFactors hp)
        (unitary_contact_support q hs R hr p hp).2.1 R hsq (Nat.dvd_of_mem_primeFactors hp)
      have hlinear : W.place a (x a) ∈ unitaryLinearPlaces K p := by
        rw [← hp']
        exact W.linear a _
      exact ⟨.inr a, Subtype.ext (hu.unique ⟨hlinear, hh a⟩ ⟨hv, hh'⟩)⟩
    · have hb' : b.val ∈ unitaryActiveContacts q hs J := by
        rw [hactive]
        exact Finset.mem_filter.mpr ⟨b.property, h⟩
      exact ⟨.inl ⟨_, hb'⟩, rfl⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

include hs in
/-- The new sample consists of the original background realization and
the independently sampled cosets at the selected primes. -/
theorem unitary_mark_final_restore (x : UnitaryMarkChoice W) (J : UnitaryTuple q)
    (hf : unitaryFree q J) (hc : ∀ p ∈ unitaryMarkPrimes W x, ¬ p ∣ unitaryTupleNorm q J) :
    let R := unitaryTimes q (unitaryMarkDivisor q W x) J
    ∃ e : (UnitaryFinalBackground q hs β J × (∀ a, β (W.place a (x a)))) ≃
        UnitaryFinalBackground q hs β R,
      ∀ b, unitaryFinalBackgroundWeight w q hs R (e b) =
        unitaryFinalBackgroundWeight w q hs J b.1 * ∏ a, w.weight _ (b.2 a) := by
  intro R
  obtain ⟨e, hb, ha⟩ := unitary_mark_final_places W q hs x J hf hc
  let P := fun b : ↥(unitaryActiveContacts q hs R) ↦ β b.val
  let a := Equiv.sumPiEquivProdPi (fun b ↦ P (e b))
  let d := Equiv.prodCongr
    (Equiv.piCongrRight (fun b ↦ Equiv.cast (congrArg β (hb b).symm)))
    (Equiv.piCongrRight (fun i ↦ Equiv.cast (congrArg β (ha i).symm)))
  refine ⟨d.trans (a.symm.trans (Equiv.piCongrLeft P e)), fun b ↦ ?_⟩
  let y := a.symm (d b)
  change (∏ i, w.weight _ ((Equiv.piCongrLeft P e y) i)) = _
  rw [← Fintype.prod_equiv e (fun i ↦ w.weight (e i).val (y i))
    (fun i ↦ w.weight i.val ((Equiv.piCongrLeft P e y) i))
      (fun i ↦ by dsimp only; rw [Equiv.piCongrLeft_apply_apply]), Fintype.prod_sum_type]
  have hw {v v' : UnitaryPlace K} (h : v = v') (t : β v) :
      w.weight v' (Equiv.cast (congrArg β h) t) = w.weight v t := by subst v'; rfl
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ hw (hb i).symm _)
    (Finset.prod_congr rfl fun i _ ↦ hw (ha i).symm _)

variable (depth : ∀ J, UnitaryFinalBackground q hs β J → ℝ)
    (T : Finset (Finset α)) (t : ℝ)
    (M : (α → ℝ × κ) → UnitaryTuple q → ℕ)
    (F : ∀ J, UnitaryFinalBackground q hs β J → ℝ)

/-- The tuple test before marking, obtained by sampling its active contacts. -/
noncomputable def unitaryFinalTest (J : UnitaryTuple q) : ℝ :=
  ∑ u, unitaryFinalBackgroundWeight w q hs J u * F J u

/-- The comparison is evaluated on the restriction, with value zero at
all excluded support and partial depth failures. -/
noncomputable def unitaryFinalRestricted (z : α → ℝ × κ) (J : UnitaryTuple q)
    (u : UnitaryFinalBackground q hs β J) (s : UnitaryFinalSample W β) : ℝ :=
  let x : UnitaryMarkChoice W := fun a ↦ (s a).1
  let R := unitaryTimes q (unitaryMarkDivisor q W x) J
  if h : unitaryFree q J ∧ ∀ p ∈ unitaryMarkPrimes W x, ¬ p ∣ unitaryTupleNorm q J then
    let y := (unitary_mark_final_restore W w q hs x J h.1 h.2).choose
      (u, fun a ↦ (s a).2)
    if (∃ a, (x a).val ∣ M z J) ∨
        ∃ D ∈ T, t < unitaryFinalPartialDepth q W hs depth D x R y then 0
    else F R y
  else 0

/-- The comparison for a fixed background realization and fixed cells.
The last prime is summed with its own coset law. The test is restricted
inside the original product, with no division by the surviving mass. -/
def UnitaryFinalPointwise (last : α) (z : α → ℝ × κ) (J : UnitaryTuple q) (b : ℝ) : Prop :=
  let U := fun a ↦ unitaryFinalCell E S mesh (z a).1 (z a).2
  ∀ u : UnitaryFinalBackground q hs β J,
    (∑ o : UnitaryFinalOrdinary W β last, ∑ p : ↥(W.window last),
      ∑ v : β (W.place last p),
        (unitaryFinalOrdinaryWeight W w U last o * unitaryContactWeight (U last) p *
          w.weight (W.place last p) v) *
          unitaryFinalRestricted W w q hs depth T t M F z J u
            ((unitaryFinalSplit W last).symm (⟨p,v⟩, o))) ≤ b

noncomputable def unitaryFinalRestrictedAverage (z : α → ℝ × κ) (J : UnitaryTuple q)
    (x : UnitaryMarkChoice W) : ℝ :=
  ∑ u, unitaryFinalBackgroundWeight w q hs J u *
    ∑ v : ∀ a, β (W.place a (x a)), (∏ a, w.weight _ (v a)) *
      unitaryFinalRestricted W w q hs depth T t M F z J u (fun a ↦ ⟨x a,v a⟩)

private theorem final_sample_total (J : UnitaryTuple q) :
    ∑ u, unitaryFinalBackgroundWeight w q hs J u = 1 := by
  unfold unitaryFinalBackgroundWeight
  rw [← Fintype.prod_sum (fun b : ↥(unitaryActiveContacts q hs J) ↦ w.weight b.val)]
  simp [w.total]

omit [Fintype κ] in
/-- Every loss is charged to the same exceptional event as in A124.
Here the two terms are conditional on the prime choice and background. -/
theorem unitary_mark_final_restore_bound (z : α → ℝ × κ) (J : UnitaryTuple q)
    (hf : unitaryFree q J) (x : UnitaryMarkChoice W)
    (hM : unitaryTupleNorm q J ∣ M z J) (hF : ∀ R y, F R y ≤ 1) :
    unitaryMarkTest q W x (unitaryFinalTest w q hs F) J ≤
      unitaryFinalRestrictedAverage W w q hs depth T t M F z J x +
        (if ∃ a, (x a).val ∣ M z J then 1
         else unitaryMarkTest q W x (unitaryFinalBadDepth q W hs w depth T t x) J) := by
  let R := unitaryTimes q (unitaryMarkDivisor q W x) J
  let P := ∀ p ∈ unitaryMarkPrimes W x, ¬ p ∣ unitaryTupleNorm q J
  by_cases h : ∃ a, (x a).val ∣ M z J
  · rw [if_pos h]
    have hz : unitaryFinalRestrictedAverage W w q hs depth T t M F z J x = 0 := by
      unfold unitaryFinalRestrictedAverage unitaryFinalRestricted
      simp only [h, true_or, if_true, dite_eq_ite, ite_self, mul_zero, Finset.sum_const_zero]
    rw [hz, zero_add]
    unfold unitaryMarkTest
    split
    · change unitaryFinalTest w q hs F R ≤ 1
      rw [← final_sample_total w q hs R]
      exact Finset.sum_le_sum fun u _ ↦ mul_le_of_le_one_right
        (Finset.prod_nonneg fun _ _ ↦ w.nonneg _ _) (hF R u)
    · exact zero_le_one
  have hc : P := by
    intro p hp hd
    obtain ⟨a, rfl⟩ := (unitary_mem_mark_primes W x).mp hp
    exact h ⟨a, hd.trans hM⟩
  rw [if_neg h, unitaryMarkTest, unitaryMarkTest, if_pos hc, if_pos hc]
  let e := (unitary_mark_final_restore W w q hs x J hf hc).choose
  let B := fun y : UnitaryFinalBackground q hs β R ↦
    ∃ D ∈ T, t < unitaryFinalPartialDepth q W hs depth D x R y
  let G := fun y : UnitaryFinalBackground q hs β R ↦ if B y then 0 else F R y
  have he : unitaryFinalRestrictedAverage W w q hs depth T t M F z J x =
      ∑ y, unitaryFinalBackgroundWeight w q hs R y * G y := by
    unfold unitaryFinalRestrictedAverage
    simp only [Finset.mul_sum]
    rw [← Fintype.sum_prod_type' (fun u (v : ∀ a, β (W.place a (x a))) ↦
      unitaryFinalBackgroundWeight w q hs J u *
      ((∏ a, w.weight _ (v a)) * unitaryFinalRestricted W w q hs depth T t M F z J u
        (fun a ↦ ⟨x a,v a⟩)))]
    refine Fintype.sum_equiv e _ _ fun b ↦ ?_
    rw [(unitary_mark_final_restore W w q hs x J hf hc).choose_spec b, mul_assoc]
    unfold unitaryFinalRestricted
    dsimp only
    rw [dif_pos (And.intro hf hc)]
    simp only [h, false_or, G, B, e, R]
  rw [he, unitaryFinalTest, unitaryFinalBadDepth, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  change unitaryFinalBackgroundWeight w q hs R y * F R y ≤
    unitaryFinalBackgroundWeight w q hs R y * G y +
      (if B y then unitaryFinalBackgroundWeight w q hs R y else 0)
  by_cases hb : B y
  · rw [if_pos hb, show G y = 0 from if_pos hb, mul_zero, zero_add]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ w.nonneg _ _) (hF R y)
  · rw [if_neg hb, show G y = F R y from if_neg hb, add_zero]

variable (I : ι → Set ℝ) (A : UnitaryTuple q) (c : UnitaryLabels q) (X : ι → ℝ)

private theorem final_restricted_point (last : α) (y : UnitaryMarkChoice W)
    (he : ∀ a (p : ↥(W.window a)),
      p.val ∈ unitaryFinalCell E S mesh (r.base a p) (r.cell a p))
    (J : UnitaryTuple q) {b : ℝ}
    (hpoint : UnitaryFinalPointwise W w mesh (E := E) q hs depth T t M F last
      (unitaryFinalIndex mesh W r y) J b) :
    let z := unitaryFinalIndex mesh W r y
    (∑ x ∈ unitaryFinalFibre mesh W r z,
      unitaryFinalPrimeWeight mesh W E z x *
        unitaryFinalRestrictedAverage W w q hs depth T t M F z J x) ≤ b := by
  intro z
  let U := fun a ↦ unitaryFinalCell E S mesh (z a).1 (z a).2
  let G := fun u ↦ unitaryFinalRestricted W w q hs depth T t M F z J u
  unfold unitaryFinalRestrictedAverage
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ u, unitaryFinalBackgroundWeight w q hs J u * b := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      simp only [← Finset.mul_sum]
      simp_rw [mul_left_comm (unitaryFinalPrimeWeight mesh W E z _)
        (unitaryFinalBackgroundWeight w q hs J u)]
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ ↦ w.nonneg _ _)
      rw [← unitary_mark_final_sample W w mesh r y he (G u),
        unitary_mark_final_split W w U last]
      exact hpoint u
    _ = b := by rw [← Finset.sum_mul, final_sample_total, one_mul]

/-- Average the pointwise comparison over the frozen divided box.
The denominator is that of the whole squarefree box at these endpoints. -/
theorem unitary_mark_final_restricted_cell (last : α) (y : UnitaryMarkChoice W)
    (he : ∀ a (p : ↥(W.window a)),
      p.val ∈ unitaryFinalCell E S mesh (r.base a p) (r.cell a p))
    {b : ℝ} (hb : 0 ≤ b)
    (hpoint : ∀ J ∈ (unitaryBoxes q I (unitaryDivClass q A c)
      (unitaryMarkMeshScale W mesh q A X r y)).filter (unitaryFree q),
      UnitaryFinalPointwise W w mesh (E := E) q hs depth T t M F last
        (unitaryFinalIndex mesh W r y) J b) :
    let z := unitaryFinalIndex mesh W r y
    (∑ x ∈ unitaryFinalFibre mesh W r z, unitaryFinalPrimeWeight mesh W E z x *
      unitaryMarkAverage q I (unitaryDivClass q A c)
        (unitaryMarkMeshScale W mesh q A X r x)
        (fun J ↦ unitaryFinalRestrictedAverage W w q hs depth T t M F z J x)) ≤ b := by
  intro z
  let Y := unitaryMarkMeshScale W mesh q A X r y
  let B := (unitaryBoxes q I (unitaryDivClass q A c) Y).filter (unitaryFree q)
  let N := unitaryPopulation q I (unitaryFree q) (unitaryDivClass q A c) Y
  let G := fun x J ↦ unitaryFinalRestrictedAverage W w q hs depth T t M F z J x
  calc
    _ = ∑ x ∈ unitaryFinalFibre mesh W r z, unitaryFinalPrimeWeight mesh W E z x *
        ((∑ J ∈ B, G x J) / N) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxy := (Finset.mem_filter.mp hx).2
      have hscale : unitaryMarkMeshScale W mesh q A X r x = Y :=
        unitary_mark_mesh_scale_eq W mesh q A X r x y fun a ↦ Prod.mk.inj (congrFun hxy a)
      rw [hscale]
      rfl
    _ ≤ b := by
      simp only [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc
        _ ≤ (∑ _J ∈ B, b) / N := div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun J hJ ↦ final_restricted_point W w mesh r q hs depth T t M F
            last y he J (hpoint J hJ)) (Nat.cast_nonneg _)
        _ ≤ b := by
          rw [Finset.sum_const, nsmul_eq_mul]
          change (N * b) / N ≤ b
          by_cases h : N = 0
          · simp [h, hb]
          · rw [mul_div_cancel_left₀ _ h]

variable {N : ℕ} {block : α → ℕ} (g : UnitaryFixed E S N block)
    {ζ L c₀ : ℝ}

/-- A supplied smooth comparison at each background realization, with
the full product and geometric last-contact factorization fixed. -/
def UnitaryFinalSmooth (last : α) (b : ℝ) : Prop :=
  ∀ y : UnitaryMarkChoice W, ∀ J ∈ (unitaryBoxes q I (unitaryDivClass q A c)
      (unitaryMarkMeshScale W mesh q A X r y)).filter (unitaryFree q),
      let z := unitaryFinalIndex mesh W r y
      let U := fun a ↦ unitaryFinalCell E S mesh (z a).1 (z a).2
      UnitaryFinalLastContact (Γ := fun p ↦ β (unitaryFinalPlace W last (y last) p)) (U last)
        (unitaryFinalOrdinaryWeight W w U last)
        (fun p ↦ w.weight (unitaryFinalPlace W last (y last) p))
        (fun o p v ↦ unitaryFinalOrdinaryWeight W w U last o *
          unitaryContactWeight (U last) p * w.weight (unitaryFinalPlace W last (y last) p) v) →
      UnitaryFinalPointwise W w mesh (E := E) q hs depth T t M F last z J b

private theorem final_restricted_law (last : α)
    (hr : ∀ a p, UnitaryMeshBlock g L ((1 - unitaryScaleBeta N) * Real.log L) a
      (r.base a p) ∧
      p.val ∈ unitaryFinalCell E S mesh (r.base a p) (r.cell a p) ∧
      unitaryFinalCell E S mesh (r.base a p) (r.cell a p) ⊆ W.window a ∧
      UnitaryFinalContact g mesh L c₀ a (r.base a p) (r.cell a p))
    (hn : ∀ a, (W.window a).Nonempty)
    {b : ℝ} (hb : 0 ≤ b)
    (hpoint : UnitaryFinalSmooth W w mesh r (E := E) q hs depth T t M F I A c X last b) :
    (∑ x : UnitaryMarkChoice W, unitaryMarkProbability W x *
      unitaryMarkAverage q I (unitaryDivClass q A c)
        (unitaryMarkMeshScale W mesh q A X r x)
        (fun J ↦ unitaryFinalRestrictedAverage W w q hs depth T t M F
          (unitaryFinalIndex mesh W r x) J x)) ≤ b := by
  have he a p := (hr a p).2.1
  have hpart := unitary_mark_final_partition mesh W r (E := E) he
  have hsum := hpart (fun _ ↦ 1)
  simp only [mul_one, unitary_mark_probability_sum W hn] at hsum
  rw [hpart, ← mul_one b, hsum, Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz ↦ ?_
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz
  rw [mul_left_comm b]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun a _ ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
      (unitary_mark_m_pos W a (hn a)).le)
  let z := unitaryFinalIndex mesh W r y
  let U := fun a ↦ unitaryFinalCell E S mesh (z a).1 (z a).2
  have hU (a : α) : U a ⊆ W.window a ∧
      (∑ p ∈ U a, unitaryContactWeight (U a) p) = 1 ∧
      ∀ p, 0 ≤ unitaryContactWeight (U a) p :=
    by
      have hc := (hr a (y a)).2.2.2.2.1
      exact ⟨(hr a (y a)).2.2.1, hc.2.2.2.2.1, fun p ↦ (hc.2.2.2.2.2 p).1⟩
  have hmass : ∑ x ∈ unitaryFinalFibre mesh W r z,
      unitaryFinalPrimeWeight mesh W E z x = 1 := by
    let f := fun a (p : ↥(W.window a)) ↦ unitaryContactWeight (U a) p.val
    calc
      _ = ∑ x : UnitaryMarkChoice W, ∏ a, f a (x a) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
        rw [unitary_mark_final_fibre mesh W r x y he] at hx
        obtain ⟨a, ha⟩ := not_forall.mp hx
        exact Finset.prod_eq_zero (Finset.mem_univ a) (by
          simp [f, U, z, unitaryFinalIndex, unitaryContactWeight, ha])
      _ = 1 := by
        rw [← Fintype.prod_sum f]
        refine Finset.prod_eq_one fun a _ ↦ ?_
        rw [Finset.sum_coe_sort (W.window a) (unitaryContactWeight (U a))]
        refine (Finset.sum_subset (hU a).1 ?_).symm.trans (hU a).2.1
        intro p _ hp
        simp [unitaryContactWeight, hp]
  rw [hmass, mul_one]
  refine le_trans ?_ (unitary_mark_final_restricted_cell W w mesh r q hs depth T t M F
    I A c X last y he hb (fun J hJ ↦ hpoint y J hJ
      (unitary_mark_final_lc W w U last (y last) hU)))
  exact (Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]).le

/-- The unmarked test bound uses the full exception probability and the
arithmetic comparison with the frozen mesh. -/
theorem unitary_mark_final_smooth_upper (last : α)
    (hr : ∀ a p, UnitaryMeshBlock g L ((1 - unitaryScaleBeta N) * Real.log L) a
      (r.base a p) ∧
      p.val ∈ unitaryFinalCell E S mesh (r.base a p) (r.cell a p) ∧
      unitaryFinalCell E S mesh (r.base a p) (r.cell a p) ⊆ W.window a ∧
      UnitaryFinalContact g mesh L c₀ a (r.base a p) (r.cell a p))
    (hn : ∀ a, (W.window a).Nonempty) (hclass : UnitaryMarkDivisions q W)
    {b η d : ℝ} (hb : 0 ≤ b) (hF : ∀ J u, F J u ≤ 1)
    (hM : ∀ x : UnitaryMarkChoice W, ∀ J ∈ (unitaryBoxes q I (unitaryDivClass q A c)
      (unitaryMarkMeshScale W mesh q A X r x)).filter (unitaryFree q),
      unitaryTupleNorm q J ∣ M (unitaryFinalIndex mesh W r x) J)
    (hbad : unitaryFinalException q I W A c X hs mesh r w depth T t M ≤ η)
    (hmesh : |unitaryMarkAverage q I (unitaryDivClass q A c) (unitaryDivScale q A X)
        (unitaryFinalTest w q hs F) -
      unitaryMarkMeshLaw W mesh q I A c X r (fun _ ↦ unitaryFinalTest w q hs F)| ≤ d)
    (hpoint : UnitaryFinalSmooth W w mesh r (E := E) q hs depth T t M F I A c X last b) :
    unitaryMarkAverage q I (unitaryDivClass q A c) (unitaryDivScale q A X)
      (unitaryFinalTest w q hs F) ≤ b + η + d := by
  refine (sub_le_iff_le_add'.mp ((le_abs_self _).trans hmesh)).trans (add_le_add_right ?_ _)
  refine le_trans ?_ (add_le_add (final_restricted_law W w mesh r q hs depth T t M F
    I A c X g last hr hn hb hpoint) hbad)
  unfold unitaryMarkMeshLaw unitaryFinalException
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (unitary_mark_probability_nonneg W x)
  unfold unitaryMarkMeshDivided
  rw [(hclass x).1 (unitaryDivClass q A c)]
  unfold unitaryMarkAverage
  rw [← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun J hJ ↦ ?_) (Nat.cast_nonneg _)
  exact unitary_mark_final_restore_bound W w q hs depth T t M F _
    J (Finset.mem_filter.mp hJ).2 x (hM x J hJ) hF

private theorem final_test_range (hF : ∀ J u, 0 ≤ F J u ∧ F J u ≤ 1) (J : UnitaryTuple q) :
    |unitaryFinalTest w q hs F J| ≤ 1 := by
  unfold unitaryFinalTest
  have hn u : 0 ≤ unitaryFinalBackgroundWeight w q hs J u :=
    Finset.prod_nonneg fun _ _ ↦ w.nonneg _ _
  rw [abs_of_nonneg (Finset.sum_nonneg fun u _ ↦ mul_nonneg (hn u) (hF J u).1),
    ← final_sample_total w q hs J]
  exact Finset.sum_le_sum fun u _ ↦ mul_le_of_le_one_right (hn u) (hF J u).2

/-- Apply the comparison also to the complementary test. The unmarked
population must be positive for the average of the constant one. -/
theorem unitary_mark_final_smooth (last : α)
    (hr : ∀ a p, UnitaryMeshBlock g L ((1 - unitaryScaleBeta N) * Real.log L) a
      (r.base a p) ∧
      p.val ∈ unitaryFinalCell E S mesh (r.base a p) (r.cell a p) ∧
      unitaryFinalCell E S mesh (r.base a p) (r.cell a p) ⊆ W.window a ∧
      UnitaryFinalContact g mesh L c₀ a (r.base a p) (r.cell a p))
    (hn : ∀ a, (W.window a).Nonempty) (hclass : UnitaryMarkDivisions q W)
    {b η d ε : ℝ} (hb : 0 ≤ b ∧ b ≤ 1) (hε : 0 ≤ ε)
    (hF : ∀ J u, 0 ≤ F J u ∧ F J u ≤ 1)
    (hM : ∀ x : UnitaryMarkChoice W, ∀ J ∈ (unitaryBoxes q I (unitaryDivClass q A c)
      (unitaryMarkMeshScale W mesh q A X r x)).filter (unitaryFree q),
      unitaryTupleNorm q J ∣ M (unitaryFinalIndex mesh W r x) J)
    (hbad : unitaryFinalException q I W A c X hs mesh r w depth T t M ≤ η)
    (hpop : 0 < unitaryPopulation q I (unitaryFree q) (unitaryDivClass q A c)
      (unitaryDivScale q A X))
    (hmesh : ∀ G : UnitaryTuple q → ℝ, (∀ J, |G J| ≤ 1) →
      |unitaryMarkAverage q I (unitaryDivClass q A c) (unitaryDivScale q A X) G -
        unitaryMarkMeshLaw W mesh q I A c X r (fun _ ↦ G)| ≤ d)
    (hpoint : UnitaryFinalSmooth W w mesh r (E := E) q hs depth T t M F I A c X last (b + ε))
    (hcomp : UnitaryFinalSmooth W w mesh r (E := E) q hs depth T t M
      (fun J u ↦ 1 - F J u) I A c X last (1 - b + ε)) :
    |unitaryMarkAverage q I (unitaryDivClass q A c) (unitaryDivScale q A X)
      (unitaryFinalTest w q hs F) - b| ≤ ε + η + d := by
  let G := fun J u ↦ 1 - F J u
  have hg (J : UnitaryTuple q) (u : UnitaryFinalBackground q hs β J) :
      0 ≤ G J u ∧ G J u ≤ 1 :=
    ⟨sub_nonneg.mpr (hF J u).2, sub_le_self _ (hF J u).1⟩
  have h₁ := unitary_mark_final_smooth_upper W w mesh r q hs depth T t M F I A c X g last hr hn
    hclass (add_nonneg hb.1 hε) (fun J u ↦ (hF J u).2) hM hbad
    (hmesh _ (final_test_range w q hs F hF)) hpoint
  have h₂ := unitary_mark_final_smooth_upper W w mesh r q hs depth T t M G I A c X g last hr hn
    hclass (add_nonneg (sub_nonneg.mpr hb.2) hε) (fun J u ↦ (hg J u).2) hM hbad
    (hmesh _ (final_test_range w q hs G hg)) hcomp
  have hsum (J : UnitaryTuple q) :
      unitaryFinalTest w q hs G J = 1 - unitaryFinalTest w q hs F J := by
    simp only [unitaryFinalTest, G, mul_sub, mul_one, Finset.sum_sub_distrib, final_sample_total]
  have htotal : unitaryMarkAverage q I (unitaryDivClass q A c) (unitaryDivScale q A X)
      (unitaryFinalTest w q hs G) =
      1 - unitaryMarkAverage q I (unitaryDivClass q A c) (unitaryDivScale q A X)
        (unitaryFinalTest w q hs F) := by
    unfold unitaryMarkAverage
    simp only [hsum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, sub_div]
    rw [show (↑((unitaryBoxes q I (unitaryDivClass q A c) (unitaryDivScale q A X)).filter
      (unitaryFree q)).card : ℝ) = unitaryPopulation q I (unitaryFree q)
        (unitaryDivClass q A c) (unitaryDivScale q A X) from rfl, div_self hpop.ne']
  rw [htotal] at h₂
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

variable {B σ : Type} [Field B] [NumberField B] [∀ i, Algebra B (K i)] [Fintype σ]
    (pick : ∀ p ∈ unitarySplit E \ (S : Set ℕ), UnitaryMarking B q S p)
    (ℓ : σ → (ι → ℝ) →L[ℝ] ℝ) {a₀ b₀ : ι → ℝ}
    (h : ∀ i, 2 ≤ Module.finrank ℚ (K i) → NarrowGRS (q i))
    (hp : ∀ i, 2 ≤ Module.finrank ℚ (K i) → 0 < fullZetaResidue (K i))
    (hi : ∀ i, UnitaryInterval (I i) (a₀ i) (b₀ i))

include hs h hp hi in
/-- The same assignment of cells serves every admissible box, excluded
product, last slot and test. The two smooth comparisons use the restriction
for every partial restoration before the last contact, including the
empty and full ordinary lists. -/
theorem unitary_mark_final_smooth_uniform (ht : UnitaryChebotarev) (hz : 0 < ζ)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) {R : ℝ} (hR : 0 ≤ R)
    (hstrong : UnitaryTerminalStrong q I ℓ (unitaryContactDepthLaw q hs w depth) N ζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ W : UnitaryMarkWindows K S α, UnitaryMarkCompatible q pick W →
        (∀ a, W.window a = unitaryFixedSlot g L ((1 - unitaryScaleBeta N) * log L) a) →
        (∀ a, (W.window a).Nonempty) ∧
        ∃ (r : UnitaryMarkCells W mesh) (c₀ : ℝ), 0 < c₀ ∧
          (∀ a p, UnitaryMeshBlock g L ((1 - unitaryScaleBeta N) * log L) a (r.base a p) ∧
            p.val ∈ unitaryFinalCell E S mesh (r.base a p) (r.cell a p) ∧
            unitaryFinalCell E S mesh (r.base a p) (r.cell a p) ⊆ W.window a ∧
            UnitaryFinalContact g mesh L c₀ a (r.base a p) (r.cell a p)) ∧
          ∀ (A : UnitaryTuple q) (c : UnitaryLabels q) (X : ι → ℝ),
            UnitaryMargins ℓ ζ (exp L) (unitaryDivScale q A X) →
            ∀ (M : (α → ℝ × κ) → UnitaryTuple q → ℕ),
              (∀ x : UnitaryMarkChoice W, ∀ J ∈ (unitaryBoxes q I (unitaryDivClass q A c)
                (unitaryMarkMeshScale W mesh q A X r x)).filter (unitaryFree q),
                let m := M (unitaryFinalIndex mesh W r x) J
                0 < m ∧ (m : ℝ) ≤ exp (R * L) ∧ unitaryTupleNorm q J ∣ m) →
              ∀ (last : α) (F : ∀ J, UnitaryFinalBackground q hs β J → ℝ) (b e : ℝ),
                0 ≤ b ∧ b ≤ 1 → 0 ≤ e → (∀ J u, 0 ≤ F J u ∧ F J u ≤ 1) →
                UnitaryFinalSmooth W w mesh r (E := E) q hs depth (unitaryFinalOmitted last)
                  (L ^ unitaryScaleBeta N) M F I A c X last (b + e) →
                UnitaryFinalSmooth W w mesh r (E := E) q hs depth (unitaryFinalOmitted last)
                  (L ^ unitaryScaleBeta N) M (fun J u ↦ 1 - F J u) I A c X last (1 - b + e) →
                |unitaryMarkAverage q I (unitaryDivClass q A c) (unitaryDivScale q A X)
                  (unitaryFinalTest w q hs F) - b| ≤
                    e + (ε + ((unitaryFinalOmitted last).card : ℝ) * (C * δ + 5 * ε)) +
                      (C * δ + 2 * ε) := by
  obtain ⟨C, hc, hex⟩ := unitary_mark_final_exception q I hs mesh w depth g ℓ h hp hi
    ht hz hd hd' hR hstrong
  refine ⟨C, hc, fun ε he ↦ ?_⟩
  filter_upwards [hex ε he] with L hL
  intro W hw hw'
  have hclass := unitary_mark_divisions q hs pick W hw
  obtain ⟨hn, r, c₀, hc₀, hr, hbox⟩ := hL W hw' hclass
  refine ⟨hn, r, c₀, hc₀, hr, fun A c X hx M hM last F b e hb he' hF hpoint hcomp ↦ ?_⟩
  obtain ⟨hpop, hmesh, hbad⟩ := hbox A c X hx
  exact unitary_mark_final_smooth W w mesh r q hs depth (unitaryFinalOmitted last)
    (L ^ unitaryScaleBeta N) M F I A c X g last hr hn hclass hb he' hF
    (fun x J hJ ↦ (hM x J hJ).2.2) (hbad M hM (unitaryFinalOmitted last))
    hpop hmesh hpoint hcomp

end Manin
