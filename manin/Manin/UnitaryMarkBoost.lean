import Manin.UnitaryMarkMarginals
import Manin.UnitaryMarkTransition

/-! A123. arXiv:2612.37749v1, §33, lines 7805–7819.
The only comparison estimate used below is for fixed background and active
dyadic blocks. The deletion law, the union over witnesses, and the final
passage to the unmarked box use the same grid. -/

namespace Manin

open NumberField Real
open scoped Classical nonZeroDivisors

variable {ι α β κ σ : Type} [Fintype ι] [Fintype α] [Fintype β] [Fintype κ]
    [Nonempty κ] {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    {S : Finset ℕ} {m N d : ℕ} (q : ∀ i, (Ideal (𝓞 (K i)))⁰)
    (hs : ∀ i, UnitaryRaySupport (q i) S)

private theorem divisor_prod (a : UnitaryMarkWindows K S β) (x : UnitaryMarkChoice a)
    (i : ι) :
    (unitaryMarkDivisor q a x i).val = ∏ j, (unitaryAtom q (a.place j (x j)) i).val := by
  symm
  refine Finset.prod_bij (fun j _ ↦ ⟨(x j).val, (unitary_mem_mark_primes a x).mpr ⟨j,rfl⟩⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ he ↦
      unitary_mark_injective a x (congrArg Subtype.val he)) ?_ ?_
  · intro p _
    obtain ⟨j, hj⟩ := (unitary_mem_mark_primes a x).mp p.property
    exact ⟨j, Finset.mem_univ _, Subtype.ext hj⟩
  · intro j _
    dsimp only
    rw [unitary_mark_place_at]

omit [Fintype β] in
private theorem divisor_slice (a : UnitaryMarkWindows K S β) (x : UnitaryMarkChoice a)
    (T : Finset β) (i : ι) :
    (unitaryMarkDivisor q (unitaryMarkSlice a (· ∈ T)) (fun j ↦ x j.val) i).val =
      ∏ j ∈ T, (unitaryAtom q (a.place j (x j)) i).val := by
  rw [divisor_prod]
  exact Finset.prod_coe_sort T (fun j ↦ (unitaryAtom q (a.place j (x j)) i).val)

variable {A : UnitaryPlace K → Type} [∀ b, Fintype (A b)] (w : UnitaryPlaceWeights A)
    (f : ∀ J : UnitaryTuple q, (∀ b : ↥(unitaryActiveContacts q hs J), A b.val) → κ → ℝ)

include hs in
/-- The full depth on the retained contacts is the maximum of zero and the factor depths. -/
noncomputable def unitaryFactorMaximum (J : UnitaryTuple q)
    (y : ∀ b : ↥(unitaryActiveContacts q hs J), A b.val) : ℝ :=
  max 0 (Finset.univ.sup' Finset.univ_nonempty (f J y))

variable (excluded : UnitaryTuple q → Finset ℕ) (V : UnitaryMarkWindows K S (Fin m × α))

/-- Membership in the prescribed intervening deletion, used consistently
in the marked divisor and the transition law. -/
def unitaryFactorDeleted (D : Finset (Fin m × α)) (j : Fin m × α) : Prop := j ∈ D

private theorem divisor_deleted (z : UnitaryMarkChoice V) (T : Finset (Fin m × α)) (i : ι) :
    (unitaryMarkDivisor q (unitaryMarkSlice V (unitaryFactorDeleted T)) (fun j ↦ z j.val) i).val =
      ∏ j ∈ T, (unitaryAtom q (V.place j (z j)) i).val := by
  rw [divisor_prod]
  exact (Finset.prod_subtype (p := unitaryFactorDeleted T) T (fun j ↦ Iff.rfl)
    (fun j ↦ (unitaryAtom q (V.place j (z j)) i).val)).symm

/-- A factor's contribution on the common sample, using the same division
and contact restriction as the depth of the whole tuple. -/
noncomputable def unitaryFactorDeletion (z : UnitaryMarkChoice V) (J : UnitaryTuple q)
    (y : ∀ b : ↥(unitaryActiveContacts q hs J), A b.val)
    (D : Finset (Fin m × α)) (i : κ) : ℝ :=
  unitaryDeletionDepth q hs (fun R x ↦ f R x i) V (unitaryFactorDeleted D) z J y

theorem unitary_factor_deletion_max (z : UnitaryMarkChoice V) (J : UnitaryTuple q)
    (y : ∀ b : ↥(unitaryActiveContacts q hs J), A b.val)
    (D : Finset (Fin m × α)) :
    (unitaryContactJointLaw q hs w (unitaryFactorMaximum q hs f) V).depth z J y D =
      max 0 (Finset.univ.sup' Finset.univ_nonempty (unitaryFactorDeletion q hs f V z J y D)) := by
  dsimp only [unitaryContactJointLaw, unitaryDeletionDepth, unitaryFactorMaximum]
  split
  · rename_i h
    apply congrArg (max 0)
    apply congrArg (Finset.univ.sup' Finset.univ_nonempty)
    funext i
    dsimp only [unitaryFactorDeletion, unitaryDeletionDepth]
    split
    · rfl
    · rename_i hn
      exact (hn h).elim
  · rename_i h
    have he : unitaryFactorDeletion q hs f V z J y D = fun _ ↦ 0 := by
      funext i
      dsimp only [unitaryFactorDeletion, unitaryDeletionDepth]
      split
      · rename_i hn
        exact (h hn).elim
      · rfl
    rw [he, Finset.sup'_const, max_self]

omit [Fintype κ] [Nonempty κ] [∀ b, Fintype (A b)] in
private theorem factor_deletion_eq (z : UnitaryMarkChoice V) (J : UnitaryTuple q)
    (y : ∀ b : ↥(unitaryActiveContacts q hs J), A b.val)
    (D : Finset (Fin m × α)) (i : κ) (M : UnitaryTuple q)
    (hM : unitaryTimes q (unitaryMarkDivisor q (unitaryMarkSlice V (unitaryFactorDeleted D))
      (fun j ↦ z j.val)) M = J) (h : unitaryActiveContacts q hs M ⊆ unitaryActiveContacts q hs J) :
    unitaryFactorDeletion q hs f V z J y D i =
      f M (unitaryRestrictSample (A := A) h y) i := by
  let a := unitaryMarkSlice V (unitaryFactorDeleted D)
  let x : UnitaryMarkChoice a := fun j ↦ z j.val
  have he : ∃ R, unitaryTimes q (unitaryMarkDivisor q a x) R = J ∧
      unitaryActiveContacts q hs R ⊆ unitaryActiveContacts q hs J := ⟨M, hM, h⟩
  dsimp only [unitaryFactorDeletion, unitaryDeletionDepth]
  split
  · rename_i hr
    have heq : hr.choose = M := unitary_times_inj q _ (hr.choose_spec.1.trans hM.symm)
    subst M
    rfl
  · rename_i hn
    exact (hn he).elim

/-- The §32 test on a fixed active list and background. Every partial
restoration uses the same contact sample as the full restoration. -/
def unitaryFactorTest (a : UnitaryMarkWindows K S β) (i : κ) (t u : ℝ)
    (x : UnitaryMarkChoice a) (M : UnitaryTuple q)
    (y : ∀ b : ↥(unitaryActiveContacts q hs
      (unitaryTimes q (unitaryMarkDivisor q a x) M)), A b.val) : Prop :=
  let J := unitaryTimes q (unitaryMarkDivisor q a x) M
  u / 2 < f J y i ∧
    ∀ T : Finset β, ∃ R,
      unitaryTimes q (unitaryMarkDivisor q (unitaryMarkSlice a (· ∈ T)) (fun j ↦ x j.val)) R = J ∧
      ∃ h : unitaryActiveContacts q hs R ⊆ unitaryActiveContacts q hs J,
        unitaryFactorMaximum q hs f R (unitaryRestrictSample (A := A) h y) ≤ t

/-- Integrate over the retained contacts before averaging active primes. -/
noncomputable def unitaryFactorMass (a : UnitaryMarkWindows K S β) (i : κ) (t u : ℝ)
    (x : UnitaryMarkChoice a) (M : UnitaryTuple q) : ℝ :=
  let J := unitaryTimes q (unitaryMarkDivisor q a x) M
  ∑ y : ∀ b : ↥(unitaryActiveContacts q hs J), A b.val,
    if unitaryFactorTest q hs f a i t u x M y then ∏ b, w.weight b.val (y b) else 0

theorem unitary_factor_mass_nonneg (a : UnitaryMarkWindows K S β) (i : κ) (t u : ℝ)
    (x : UnitaryMarkChoice a) (M : UnitaryTuple q) :
    0 ≤ unitaryFactorMass q hs w f a i t u x M := by
  refine Finset.sum_nonneg fun y _ ↦ ?_
  split
  · exact Finset.prod_nonneg fun b _ ↦ w.nonneg _ _
  · exact le_rfl

variable (factor : α → κ) (k : ℕ) (i : κ) (D : Finset (Fin m × α))

/-- The active list carries only the slots of the selected factor in round k. -/
noncomputable def unitaryFactorSlots :=
  unitaryMarkSlice (unitaryMarkSlice V (fun j ↦ ¬ unitaryFactorDeleted D j))
    (unitaryActive k (fun a ↦ factor a = i) (unitaryFactorDeleted D))

omit [∀ b, Fintype (A b)] in
private theorem transfer_partial (z : UnitaryMarkChoice V) (J : UnitaryTuple q)
    (y : ∀ b : ↥(unitaryActiveContacts q hs J), A b.val)
    (hd : ∀ a ∈ D, k < a.1.val) (t u : ℝ)
    (hfull : u / 2 < unitaryFactorDeletion q hs f V z J y D i)
    (hpart : ∀ U ⊆ unitaryMarkActiveSlots factor k i,
      max 0 (Finset.univ.sup' Finset.univ_nonempty
        (unitaryFactorDeletion q hs f V z J y (D ∪ (unitaryMarkActiveSlots factor k i \ U)))) ≤ t)
    (J' M : UnitaryTuple q) (hf' : unitaryFree q J')
    (hJ' : unitaryTimes q (unitaryMarkDivisor q (unitaryMarkSlice V (unitaryFactorDeleted D))
      (fun j ↦ z j.val)) J' = J)
    (h : unitaryActiveContacts q hs J' ⊆ unitaryActiveContacts q hs J)
    (hM : unitaryTimes q (unitaryMarkDivisor q (unitaryFactorSlots V factor k i D)
      (fun j ↦ z j.val.val)) M = J') :
    let a := unitaryFactorSlots V factor k i D
    let x : UnitaryMarkChoice a := fun j ↦ z j.val.val
    ∀ h' : unitaryActiveContacts q hs (unitaryTimes q (unitaryMarkDivisor q a x) M) ⊆
        unitaryActiveContacts q hs J,
      unitaryFactorTest q hs f a i t u x M (unitaryRestrictSample (A := A) h' y) := by
  intro a x
  let b := unitaryMarkSlice V (unitaryFactorDeleted D)
  let P := unitaryActive k (fun j ↦ factor j = i) (unitaryFactorDeleted D)
  let r : UnitaryMarkChoice b := fun j ↦ z j.val
  have hx : ∀ j, unitaryHits q (a.place j (x j)) J' := by
    rw [← hM]
    exact (unitary_mark_hits q a x _).mp
      ((unitary_prescription_dvd q hs (unitary_mark_eligible a x) _
        (unitary_mark_linear a x) _).mp (fun l ↦ dvd_mul_right _ _))
  unfold unitaryFactorTest
  dsimp only
  rw [hM]
  intro h'
  refine ⟨?_, ?_⟩
  · rw [factor_deletion_eq q hs f V z J y D i J' hJ' h] at hfull
    exact hfull
  · intro T
    let g : {j // P j} → Fin m × α := fun j ↦ j.val.val
    let R := T.image g
    have hg : Function.Injective g := fun _ _ he ↦ Subtype.ext (Subtype.ext he)
    have hR : R ⊆ unitaryMarkActiveSlots factor k i := by
      intro j hj
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.property⟩
    have hdis : Disjoint D R := by
      refine Finset.disjoint_left.mpr fun j hj hj' ↦ ?_
      exact (hd j hj).ne' (Finset.mem_filter.mp (hR hj')).2.1
    have hbound := hpart (unitaryMarkActiveSlots factor k i \ R) Finset.sdiff_subset
    rw [Finset.sdiff_sdiff_eq_self hR] at hbound
    let a' := unitaryMarkSlice a (· ∈ T)
    let x' : UnitaryMarkChoice a' := fun j ↦ x j.val
    obtain ⟨M', ⟨hM', _, hact'⟩, _⟩ := unitary_mark_deleted_contacts q hs a' J' hf' x'
      (fun j ↦ hx j.val)
    have h' : unitaryActiveContacts q hs M' ⊆ unitaryActiveContacts q hs J' :=
      hact'.symm ▸ Finset.filter_subset _ _
    have htotal : unitaryTimes q (unitaryMarkDivisor q
        (unitaryMarkSlice V (unitaryFactorDeleted (D ∪ R)))
        (fun j ↦ z j.val)) M' = J := by
      rw [← hJ', ← hM']
      refine funext fun l ↦ Subtype.ext ?_
      change (unitaryMarkDivisor q _ _ l).val * (M' l).val =
        (unitaryMarkDivisor q b r l).val *
          ((unitaryMarkDivisor q a' x' l).val * (M' l).val)
      dsimp only [b, r, a', x']
      rw [divisor_deleted, divisor_deleted, divisor_slice, Finset.prod_union hdis, mul_assoc]
      rw [show R = T.image g from rfl, Finset.prod_image hg.injOn]
      rfl
    have heq : unitaryFactorDeletion q hs f V z J y (D ∪ R) =
        f M' (unitaryRestrictSample (A := A) h' (unitaryRestrictSample (A := A) h y)) :=
      funext fun j ↦ factor_deletion_eq q hs f V z J y _ j M' htotal (h'.trans h)
    rw [heq] at hbound
    exact ⟨M', hM', h', hbound⟩

/-- The common-sample witness after the intervening deletion. -/
def unitaryFactorWitness (t u : ℝ) (z : UnitaryMarkChoice V) (J : UnitaryTuple q)
    (y : ∀ b : ↥(unitaryActiveContacts q hs J), A b.val) : Prop :=
  u / 2 < unitaryFactorDeletion q hs f V z J y D i ∧
    ∀ U ⊆ unitaryMarkActiveSlots factor k i,
      max 0 (Finset.univ.sup' Finset.univ_nonempty
        (unitaryFactorDeletion q hs f V z J y (D ∪ (unitaryMarkActiveSlots factor k i \ U)))) ≤ t

private noncomputable def pair_hit (P : α → Prop) (R : Fin m × α → Prop)
    (F : UnitaryMarkChoice (unitaryMarkSlice (unitaryMarkSlice V (fun j ↦ ¬ R j))
      (unitaryActive k P R)) → UnitaryTuple q → ℝ)
    (z : UnitaryMarkChoice V) (J : UnitaryTuple q) : ℝ :=
  let a := unitaryMarkSlice (unitaryMarkSlice V (fun j ↦ ¬ R j)) (unitaryActive k P R)
  unitaryHitTest q (unitaryMarkSlice V R) (fun j ↦ z j.val)
    (unitaryHitTest q a (fun j ↦ z j.val.val) (F (fun j ↦ z j.val.val))) J

/-- The deleted and active slots are the only marks retained in this test. -/
noncomputable def unitaryFactorHit (t u : ℝ) (z : UnitaryMarkChoice V)
    (J : UnitaryTuple q) : ℝ :=
  let a := unitaryFactorSlots V factor k i D
  pair_hit q V k (fun j ↦ factor j = i) (unitaryFactorDeleted D)
    (unitaryFactorMass q hs w f a i t u) z J

theorem unitary_factor_hit_bound (t u : ℝ) (z : UnitaryMarkChoice V) (J : UnitaryTuple q)
    (hf : unitaryFree q J) (hz : z ∈ unitaryMarkChoices q V J)
    (hd : ∀ a ∈ D, k < a.1.val) :
    (∑ y : ∀ b : ↥(unitaryActiveContacts q hs J), A b.val,
      if unitaryFactorWitness q hs f V factor k i D t u z J y then
        ∏ b, w.weight b.val (y b) else 0) ≤ unitaryFactorHit q hs w f V factor k i D t u z J := by
  let a := unitaryFactorSlots V factor k i D
  let b := unitaryMarkSlice V (unitaryFactorDeleted D)
  let v := unitaryMarkSlice V (fun j ↦ ¬ unitaryFactorDeleted D j)
  let r : UnitaryMarkChoice b := fun j ↦ z j.val
  let x : UnitaryMarkChoice a := fun j ↦ z j.val.val
  obtain ⟨J', ⟨hJ', hf', hact⟩, _⟩ := unitary_mark_deleted_contacts q hs b J hf r
    (fun j ↦ (unitary_mem_mark_choices q V J z).mp hz j.val)
  have h : unitaryActiveContacts q hs J' ⊆ unitaryActiveContacts q hs J :=
    hact.symm ▸ Finset.filter_subset _ _
  have hx : ∀ j, unitaryHits q (a.place j (x j)) J' := by
    intro j
    have hj := (unitary_mem_mark_choices q V J z).mp hz j.val.val
    rw [← hJ'] at hj
    exact (unitary_unused_hits q b v
      (unitary_mark_slice_disjoint V (unitaryFactorDeleted D)) hs r J'
      j.val (z j.val.val)).mp hj
  obtain ⟨M, ⟨hM, _, _⟩, _⟩ := unitary_mark_deleted_contacts q hs a J' hf' x hx
  let J₀ := unitaryTimes q (unitaryMarkDivisor q a x) M
  have h₀ : unitaryActiveContacts q hs J₀ ⊆ unitaryActiveContacts q hs J := by
    dsimp only [J₀]
    exact hM.symm ▸ h
  let F := fun y : (∀ b : ↥(unitaryActiveContacts q hs J₀), A b.val) ↦
    if unitaryFactorTest q hs f a i t u x M y then (1 : ℝ) else 0
  have he : unitaryFactorHit q hs w f V factor k i D t u z J =
      unitaryFactorMass q hs w f a i t u x M := by
    change unitaryHitTest q b r (unitaryHitTest q a x (unitaryFactorMass q hs w f a i t u x)) J = _
    rw [← hJ', unitary_hit_test_times, ← hM, unitary_hit_test_times]
  rw [he]
  calc
    _ ≤ ∑ y : ∀ b : ↥(unitaryActiveContacts q hs J), A b.val,
        F (unitaryRestrictSample (A := A) h₀ y) * ∏ b, w.weight b.val (y b) := by
      refine Finset.sum_le_sum fun y _ ↦ ?_
      dsimp only [F]
      rw [ite_mul, one_mul, zero_mul]
      split
      · rename_i hy
        exact (if_pos (transfer_partial q hs f V factor k i D z J y hd t u hy.1 hy.2
          J' M hf' hJ' h hM h₀)).symm.le
      · split
        · exact Finset.prod_nonneg fun b _ ↦ w.nonneg _ _
        · exact le_rfl
    _ = _ := by
      rw [unitary_restrict_sample_sum w h₀ F]
      simp only [F, ite_mul, one_mul, zero_mul, unitaryFactorMass, J₀]

variable (I : ι → Set ℝ) (c : UnitaryLabels q) (X : ι → ℝ)
    (ℓ : σ → (ι → ℝ) →L[ℝ] ℝ) {ζ L s ε C B : ℝ}

/-- Comparison at fixed dyadic blocks and fixed squarefree background.
The prime law is unchanged. The bound includes the weight of collisions
with the excluded geometric support in addition to the restricted test. -/
def UnitaryFactorComparison (a : UnitaryMarkWindows K S β) (t u error : ℝ) : Prop :=
  ∀ z ∈ unitaryMarkBlocks a, ∀ M : UnitaryTuple q, unitaryFree q M →
    (unitaryTupleNorm q M : ℝ) ≤ 2 ^ Fintype.card ι * unitaryVolume X →
    (∑ x ∈ unitaryBlockChoices a z, unitaryBlockProbability a z x *
      (if Disjoint (unitaryMarkPrimes a x) (excluded M) then
        unitaryEnlargedTest q a (unitaryFactorMass q hs w f a i t u) x M else 1)) ≤ error

/-- A collision can cost at most the whole conditional contact mass. -/
theorem unitary_factor_comparison (a : UnitaryMarkWindows K S β) (t u error : ℝ)
    (hcomp : UnitaryFactorComparison q hs w f excluded i X a t u error)
    (z : β → ℝ) (hz : z ∈ unitaryMarkBlocks a)
    (M : UnitaryTuple q) (hf : unitaryFree q M)
    (hM : (unitaryTupleNorm q M : ℝ) ≤ 2 ^ Fintype.card ι * unitaryVolume X) :
    (∑ x ∈ unitaryBlockChoices a z, unitaryBlockProbability a z x *
      unitaryEnlargedTest q a (unitaryFactorMass q hs w f a i t u) x M) ≤ error := by
  refine le_trans (Finset.sum_le_sum fun x _ ↦ ?_) (hcomp z hz M hf hM)
  have hp : 0 ≤ unitaryBlockProbability a z x := by
    refine Finset.prod_nonneg fun j _ ↦ one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _)
      (unitary_block_pos a hz j).2.le)
  refine mul_le_mul_of_nonneg_left ?_ hp
  split
  · exact le_rfl
  unfold unitaryEnlargedTest
  split
  · let J := unitaryTimes q (unitaryMarkDivisor q a x) M
    let law := unitaryContactDepthLaw q hs w (unitaryFactorMaximum q hs f)
    refine le_trans (Finset.sum_le_sum fun y _ ↦ ?_) (law.total J).le
    split
    · exact le_rfl
    · exact law.nonneg J y
  · exact zero_le_one

private theorem outer_le {γ : Type} [Fintype γ] (a : UnitaryMarkWindows K S β)
    (v : UnitaryMarkWindows K S γ) (Y : ι → ℝ) (hy : ∀ j, 0 < Y j)
    (G : (β → ℝ) → UnitaryTuple q → ℝ) (e : ℝ)
    (hG : ∀ z ∈ unitaryMarkBlocks a, ∀ M ∈ unitaryEnlarged q a.label z Y, G z M ≤ e) :
    unitaryUnusedMeasure q a v Y G ≤ unitaryUnusedMeasure q a v Y (fun _ _ ↦ 1) * e := by
  let H := fun z M ↦ e - G z M
  have h : 0 ≤ unitaryUnusedMeasure q a v Y H := by
    let H' := fun z M ↦ max (H z M) 0
    refine (unitary_unused_measure_nonneg q a v Y hy H' (fun _ _ ↦ le_max_right _ _)).trans_eq ?_
    unfold unitaryUnusedMeasure unitaryEnlargedMeasure
    refine Finset.sum_congr rfl fun z hz ↦ Finset.sum_congr rfl fun M hM ↦ ?_
    dsimp only [H', H]
    rw [max_eq_left (sub_nonneg.mpr (hG z hz M hM))]
  unfold unitaryUnusedMeasure unitaryEnlargedMeasure at h ⊢
  simp only [H, mul_sub, Finset.sum_sub_distrib, mul_one, ← mul_assoc, ← Finset.sum_mul] at h ⊢
  exact sub_nonneg.mp h

private theorem deletion_bound {γ δ : Type} [Fintype γ] [Fintype δ]
    (b : UnitaryMarkWindows K S γ) (a : UnitaryMarkWindows K S β)
    (r : UnitaryMarkWindows K S δ) (F : UnitaryMarkChoice a → UnitaryTuple q → ℝ)
    (error : ℝ) (herr : 0 ≤ error)
    (hY : ∀ x : UnitaryMarkChoice b, let Y := unitaryDivScale q (unitaryMarkDivisor q b x) X
      (∀ j, 0 < Y j) ∧
      ∀ z ∈ unitaryMarkBlocks a, ∀ M ∈ unitaryEnlarged q a.label z Y,
        (unitaryTupleNorm q M : ℝ) ≤ 2 ^ Fintype.card ι * unitaryVolume X)
    (houter : unitaryDeletionOuter q b X a r (fun _ _ _ ↦ 1) ≤ C)
    (hcomp : ∀ z ∈ unitaryMarkBlocks a, ∀ M : UnitaryTuple q, unitaryFree q M →
      (unitaryTupleNorm q M : ℝ) ≤ 2 ^ Fintype.card ι * unitaryVolume X →
      (∑ x ∈ unitaryBlockChoices a z, unitaryBlockProbability a z x *
        unitaryEnlargedTest q a F x M) ≤ error) :
    unitaryDeletionAverage q b X a r (fun _ ↦ F) ≤ C * error := by
  rw [unitary_deletion_average_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right houter herr)
  unfold unitaryDeletionOuter
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (unitary_mark_probability_nonneg b x)
  refine outer_le q a r _ (hY x).1 _ _ ?_
  intro z hz M hM
  by_cases hf : unitaryFree q M
  · exact hcomp z hz M hf ((hY x).2 z hz M hM)
  · have hzero (y : UnitaryMarkChoice a) : unitaryEnlargedTest q a F y M = 0 :=
      if_neg (fun h ↦ hf h.1)
    simp only [hzero, mul_zero, Finset.sum_const_zero]
    exact herr

private theorem transition_dom (P : α → Prop) (R : Fin m × α → Prop)
    (ht : UnitaryTransitionBounds q I c X V ℓ ζ L ε C B k P R)
    (he : 0 ≤ ε) (hB : 0 ≤ B) (error : ℝ) (herr : 0 ≤ error) :
    let v := unitaryMarkSlice V (fun j ↦ ¬ R j)
    let A := unitaryActive k P R
    let a := unitaryMarkSlice v A
    ∀ F : UnitaryMarkChoice a → UnitaryTuple q → ℝ, (∀ x M, 0 ≤ F x M) →
      (∀ z ∈ unitaryMarkBlocks a, ∀ M : UnitaryTuple q, unitaryFree q M →
        (unitaryTupleNorm q M : ℝ) ≤ 2 ^ Fintype.card ι * unitaryVolume X →
        (∑ x ∈ unitaryBlockChoices a z, unitaryBlockProbability a z x *
          unitaryEnlargedTest q a F x M) ≤ error) →
      unitaryMarkedMeasure q I V c X (pair_hit q V k P R F) ≤
        (1 + ε) * B * (C * error) := by
  intro v A a F hn hcomp
  let b := unitaryMarkSlice V R
  let r := unitaryMarkSlice v (fun j ↦ ¬ A j)
  refine (ht.2.2.2.2 (fun _ ↦ F) (fun _ ↦ hn)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (add_nonneg zero_le_one he) hB)
  refine deletion_bound q X b a r F error herr ?_ ht.2.2.2.1.2 hcomp
  intro x
  exact ⟨fun j ↦ (rpow_pos_of_pos (exp_pos L) _).trans_le (((ht.2.1 x).1.1 j).1),
    (ht.2.1 x).2⟩

/-- Apply the fixed-background comparison inside the actual deleted law.
No independence of the unused marks is required. -/
theorem unitary_factor_transition_bound (t u error : ℝ)
    (he : 0 ≤ ε) (hB : 0 ≤ B) (herr : 0 ≤ error)
    (ht : UnitaryTransitionBounds q I c X V ℓ ζ L ε C B k (fun j ↦ factor j = i)
      (unitaryFactorDeleted D))
    (hcomp : UnitaryFactorComparison q hs w f excluded i X (unitaryFactorSlots V factor k i D)
      t u error) :
    unitaryMarkedMeasure q I V c X (unitaryFactorHit q hs w f V factor k i D t u) ≤
      (1 + ε) * B * (C * error) := by
  let a := unitaryFactorSlots V factor k i D
  exact transition_dom q V k I c X ℓ (fun j ↦ factor j = i) (unitaryFactorDeleted D)
    ht he hB error herr
    (unitaryFactorMass q hs w f a i t u) (unitary_factor_mass_nonneg q hs w f a i t u)
    (unitary_factor_comparison q hs w f excluded i X a t u error hcomp)

/-- The bad mass on the common sample at one round. -/
noncomputable def unitaryRoundBad (joint : UnitaryInitialJointLaw q V) (d k : ℕ) (t : ℝ)
    (z : UnitaryMarkChoice V) (J : UnitaryTuple q) : ℝ :=
  ∑ y ∈ joint.support z J, if unitaryMarkGood q V joint d k t z J y then 0
    else joint.weight z J y

private theorem marked_union {γ : Type} (T : Finset γ)
    (G H : UnitaryMarkChoice V → UnitaryTuple q → ℝ)
    (F : γ → UnitaryMarkChoice V → UnitaryTuple q → ℝ)
    (hpoint : ∀ J ∈ (unitaryBoxes q I c X).filter (unitaryFree q),
      ∀ z ∈ unitaryMarkChoices q V J, G z J - H z J ≤ ∑ a ∈ T, F a z J) :
    unitaryMarkedMeasure q I V c X G - unitaryMarkedMeasure q I V c X H ≤
      ∑ a ∈ T, unitaryMarkedMeasure q I V c X (F a) := by
  unfold unitaryMarkedMeasure
  rw [← sub_div, ← Finset.sum_div, Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun J hJ ↦ ?_) (Nat.cast_nonneg _)
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun z hz ↦ ?_
  rw [← mul_sub, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hpoint J hJ z hz) (Finset.prod_nonneg fun a _ ↦
    inv_nonneg.mpr (unitary_mark_m_pos V a ⟨(z a).val, (z a).property⟩).le)

/-- The error for one application of the joint comparison. -/
noncomputable def unitaryFactorError (N : ℕ) (s L : ℝ) (k : ℕ) : ℝ :=
  L ^ (-(1/2:ℝ)) + L ^ (-unitaryScaleBeta N) +
    exp (-3 * (unitaryScaleBeta N / 2) * (s * (1 + unitaryScaleBeta N / 2)^k))

/-- The common sample is evaluated only on the marked squarefree box. -/
def UnitaryContactLipschitz (c₀ : ℝ) : Prop :=
  let joint := unitaryContactJointLaw q hs w (unitaryFactorMaximum q hs f) V
  ∀ J ∈ (unitaryBoxes q I c X).filter (unitaryFree q), ∀ z ∈ unitaryMarkChoices q V J,
    ∀ y : joint.Ω z J, ∀ D R : Finset (Fin m × α), Disjoint D R →
      |joint.depth z J y (D ∪ R) - joint.depth z J y D| ≤
        c₀ * ∑ a ∈ R, log ((z a).val : ℝ)

variable {c₀ H : ℝ}

/-- One estimate suffices for every factor and intervening subset. -/
theorem unitary_factor_round_bound (hgrid : UnitaryDeletionGrid (N := N) V d s L ε)
    (hd : 0 < d) (hk : k < m) (hc : 0 ≤ c₀) (hε : c₀ * ε ≤ 1 / 2)
    (he : 0 ≤ ε) (hL : 0 < L) (hB : 0 ≤ B) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hlip : UnitaryContactLipschitz q hs w f V I c X c₀)
    (ht : ∀ (i : κ) (D : Finset (Fin m × α)), D ⊆ unitaryIntervening k d →
      UnitaryTransitionBounds q I c X V ℓ ζ L ε C B k (fun j ↦ factor j = i)
        (unitaryFactorDeleted D))
    (hcomp : ∀ (i : κ) (D : Finset (Fin m × α)), D ⊆ unitaryIntervening k d →
      UnitaryFactorComparison q hs w f excluded i X (unitaryFactorSlots V factor k i D)
        (L * exp (-(s * (1 + unitaryScaleBeta N / 2)^k)))
        (L * exp (-(s * (1 + unitaryScaleBeta N / 2)^(k + 1))))
        (H * unitaryFactorError N s L k)) :
    let joint := unitaryContactJointLaw q hs w (unitaryFactorMaximum q hs f) V
    let t := fun r : ℕ ↦ L * exp (-(s * (1 + unitaryScaleBeta N / 2)^r))
    unitaryMarkedMeasure q I V c X (unitaryRoundBad q V joint d (k + 1) (t (k + 1))) -
      unitaryMarkedMeasure q I V c X (unitaryRoundBad q V joint d k (t k)) ≤
      (Fintype.card κ : ℝ) * 2 ^ ((d - 1) * Fintype.card α) *
        ((1 + ε) * B * (C * (H * unitaryFactorError N s L k))) := by
  intro joint t
  let T := (Finset.univ : Finset κ) ×ˢ (unitaryIntervening (m := m) (α := α) k d).powerset
  let F := fun p : κ × Finset (Fin m × α) ↦
    unitaryFactorHit q hs w f V factor k p.1 p.2 (t k) (t (k + 1))
  have herr : 0 ≤ H * unitaryFactorError N s L k := by unfold unitaryFactorError; positivity
  refine (marked_union q V I c X T
    (unitaryRoundBad q V joint d (k + 1) (t (k + 1))) (unitaryRoundBad q V joint d k (t k))
    F ?_).trans ?_
  · intro J hJ z hz
    let G := fun (p : κ × Finset (Fin m × α)) (y : joint.Ω z J) ↦
      if unitaryFactorWitness q hs f V factor k p.1 p.2 (t k) (t (k + 1)) z J y then
        joint.weight z J y else 0
    refine le_trans (b := ∑ p ∈ T, ∑ y ∈ joint.support z J, G p y) ?_ ?_
    · unfold unitaryRoundBad
      rw [← Finset.sum_sub_distrib, Finset.sum_comm]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      have hn (p) : 0 ≤ G p y := by
        unfold G
        split
        · exact joint.nonneg z J y
        · exact le_rfl
      by_cases hg : unitaryMarkGood q V joint d k (t k) z J y
      · by_cases hg' : unitaryMarkGood q V joint d (k + 1) (t (k + 1)) z J y
        · rw [if_pos hg, if_pos hg', sub_self]
          exact Finset.sum_nonneg fun p _ ↦ hn p
        rw [if_pos hg, if_neg hg', sub_zero]
        obtain ⟨i, D, hD, hfull, hp⟩ := unitary_mark_transition_witness q V joint factor
          (unitaryFactorDeletion q hs f V) hgrid hd hk hc hε hL z J y
          (unitary_factor_deletion_max q hs w f V z J y) (hlip J hJ z hz y) hg hg'
        have hp' : unitaryFactorWitness q hs f V factor k i D (t k) (t (k + 1)) z J y :=
          ⟨hfull, fun U hU ↦
            (unitary_factor_deletion_max q hs w f V z J y _).symm.trans_le (hp U hU).2⟩
        have hmem : (i, D) ∈ T := Finset.mem_product.mpr ⟨Finset.mem_univ i, hD⟩
        refine le_trans ?_ (Finset.single_le_sum (fun p _ ↦ hn p) hmem)
        exact (if_pos hp').symm.le
      · rw [if_neg hg]
        refine le_trans ?_ (Finset.sum_nonneg fun p _ ↦ hn p)
        split
        · exact sub_nonpos.mpr (joint.nonneg z J y)
        · exact (sub_self _).le
    · refine Finset.sum_le_sum fun p hp ↦ ?_
      have hD := Finset.mem_powerset.mp (Finset.mem_product.mp hp).2
      exact unitary_factor_hit_bound q hs w f V factor k p.1 p.2 (t k) (t (k + 1))
        z J (Finset.mem_filter.mp hJ).2 hz (fun a ha ↦ (Finset.mem_filter.mp (hD ha)).2.1)
  · refine le_trans (b := ∑ _p ∈ T, (1 + ε) * B * (C * (H * unitaryFactorError N s L k)))
      (Finset.sum_le_sum fun p hp ↦ ?_) ?_
    · have hD := Finset.mem_powerset.mp (Finset.mem_product.mp hp).2
      exact unitary_factor_transition_bound q hs w f excluded V factor k p.1 p.2 I c X ℓ
        (t k) (t (k + 1)) _ he hB herr (ht _ _ hD) (hcomp _ _ hD)
    · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_univ, Nat.cast_mul]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        (mul_nonneg (mul_nonneg (add_nonneg zero_le_one he) hB) (mul_nonneg hC herr))
      exact_mod_cast unitary_deletion_count (m := m) (α := α) k d

private theorem empty_depth_hit (law : UnitaryDepthLaw (UnitaryTuple q)) (t : ℝ)
    (P : Fin m × α → Prop) (hP : ∀ a, ¬ P a) (z : UnitaryMarkChoice V) (J : UnitaryTuple q) :
    unitaryInitialDepthHit q V law t P z J = unitaryDepthTest law t J := by
  let a := unitaryMarkSlice V P
  let x : UnitaryMarkChoice a := fun j ↦ z j.val
  have hJ : unitaryTimes q (unitaryMarkDivisor q a x) J = J := by
    refine funext fun l ↦ Subtype.ext ?_
    change (unitaryMarkDivisor q a x l).val * (J l).val = _
    have hempty : IsEmpty {j // P j} := ⟨fun j ↦ hP j.val j.property⟩
    rw [divisor_prod, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  unfold unitaryInitialDepthHit
  exact (congrArg (unitaryHitTest q a x (unitaryDepthTest law t)) hJ.symm).trans
    (unitary_hit_test_times q a x (unitaryDepthTest law t) J)

/-- The final bad mass only tests the depth of the unmarked tuple. -/
theorem unitary_factor_round_final (z : UnitaryMarkChoice V) (J : UnitaryTuple q) (t : ℝ)
    (hf : unitaryFree q J) (hz : z ∈ unitaryMarkChoices q V J) :
    unitaryRoundBad q V (unitaryContactJointLaw q hs w (unitaryFactorMaximum q hs f) V)
      d m t z J =
    unitaryDepthTest (unitaryContactDepthLaw q hs w (unitaryFactorMaximum q hs f)) t J := by
  let joint := unitaryContactJointLaw q hs w (unitaryFactorMaximum q hs f) V
  have h := unitary_mark_contact_tail q hs w (unitaryFactorMaximum q hs f)
    V J hf z hz ∅ t
  refine Eq.trans ?_ (h.trans ?_)
  · unfold unitaryRoundBad
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [if_congr (unitary_mark_good_final q V joint d t z J y) rfl rfl]
    by_cases ht : joint.depth z J y ∅ ≤ t
    · rw [if_pos ht, if_neg (not_lt.mpr ht)]
    · rw [if_neg ht, if_pos (lt_of_not_ge ht)]
  · exact empty_depth_hit q V (unitaryContactDepthLaw q hs w (unitaryFactorMaximum q hs f))
      t (· ∈ (∅ : Finset _)) (fun a ↦ by simp) z J

/-- The three terms in the round error, summed over the grid of §33. -/
noncomputable def unitaryBoostError (N m : ℕ) (s L : ℝ) : ℝ :=
  (m : ℝ) * (L ^ (-(1/2:ℝ)) + L ^ (-unitaryScaleBeta N)) +
    ∑ k ∈ Finset.range m, exp (-3 * (unitaryScaleBeta N / 2) *
      (s * (1 + unitaryScaleBeta N / 2)^k))

/-- The final marked-to-unmarked comparison. The initial error, round
errors and forgetting error are all on the original box. -/
theorem unitary_mark_boost_bound (hgrid : UnitaryDeletionGrid (N := N) V d s L ε)
    (hd : 0 < d) (hc : 0 ≤ c₀) (hε : c₀ * ε ≤ 1 / 2)
    (he : 0 ≤ ε) (hL : 0 < L) (hB : 0 ≤ B) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hlip : UnitaryContactLipschitz q hs w f V I c X c₀)
    (ht : ∀ k < m, ∀ (i : κ) (D : Finset (Fin m × α)), D ⊆ unitaryIntervening k d →
      UnitaryTransitionBounds q I c X V ℓ ζ L ε C B k (fun j ↦ factor j = i)
        (unitaryFactorDeleted D))
    (hcomp : ∀ k < m, ∀ (i : κ) (D : Finset (Fin m × α)), D ⊆ unitaryIntervening k d →
      UnitaryFactorComparison q hs w f excluded i X (unitaryFactorSlots V factor k i D)
        (L * exp (-(s * (1 + unitaryScaleBeta N / 2)^k)))
        (L * exp (-(s * (1 + unitaryScaleBeta N / 2)^(k + 1))))
        (H * unitaryFactorError N s L k))
    (hforget : ∀ F : UnitaryTuple q → ℝ, (∀ J, |F J| ≤ 1) →
      |unitaryMarkedMeasure q I V c X (fun _ ↦ F) - unitaryMarkAverage q I c X F| ≤ ε)
    (hinit : ∀ D : Fin m × α → Prop,
      unitaryMarkedMeasure q I V c X (fun z ↦
        unitaryHitTest q (unitaryMarkSlice V D) (fun a ↦ z a.val)
          (unitaryDepthTest (unitaryContactDepthLaw q hs w (unitaryFactorMaximum q hs f))
            (L * exp (-s) / 2))) ≤ ε) :
    unitaryMarkAverage q I c X
      (unitaryDepthTest (unitaryContactDepthLaw q hs w (unitaryFactorMaximum q hs f))
        (L ^ unitaryScaleBeta N)) ≤
      (2 ^ (d * Fintype.card α) + 1) * ε +
        ((Fintype.card κ : ℝ) * 2 ^ ((d - 1) * Fintype.card α) *
          ((1 + ε) * B * (C * H))) * unitaryBoostError N m s L := by
  let law := unitaryContactDepthLaw q hs w (unitaryFactorMaximum q hs f)
  let joint := unitaryContactJointLaw q hs w (unitaryFactorMaximum q hs f) V
  let t := fun r : ℕ ↦ L * exp (-(s * (1 + unitaryScaleBeta N / 2)^r))
  let b := fun k ↦ unitaryMarkedMeasure q I V c X (unitaryRoundBad q V joint d k (t k))
  let F := unitaryDepthTest law (L ^ unitaryScaleBeta N)
  have h0 : b 0 ≤ 2 ^ (d * Fintype.card α) * ε := by
    have h := unitary_mark_contact_complement q hs w (unitaryFactorMaximum q hs f)
      V I c X d hL.le he hinit
    change unitaryMarkedMeasure q I V c X (unitaryInitialBad q V joint d (L * exp (-s))) ≤ _ at h
    rw [show unitaryInitialBad q V joint d (L * exp (-s)) = unitaryRoundBad q V joint d 0
      (L * exp (-s)) from funext fun z ↦ funext fun J ↦
        unitary_mark_good_initial q V joint d _ z J] at h
    simpa only [b, t, pow_zero, mul_one] using h
  have hf : b m = unitaryMarkedMeasure q I V c X (fun _ ↦ F) := by
    have ht' : t m = L ^ unitaryScaleBeta N := hgrid.1
    dsimp only [b]
    rw [ht']
    unfold unitaryMarkedMeasure
    congr 1
    refine Finset.sum_congr rfl fun J hJ ↦ Finset.sum_congr rfl fun z hz ↦ ?_
    exact congrArg (unitaryMarkWeight V * ·)
      (unitary_factor_round_final q hs w f V (d := d) z J _ (Finset.mem_filter.mp hJ).2 hz)
  let M := (Fintype.card κ : ℝ) * 2 ^ ((d - 1) * Fintype.card α) * ((1 + ε) * B * (C * H))
  have hs' : b m - b 0 ≤ M * unitaryBoostError N m s L := by
    have hsum : unitaryBoostError N m s L = ∑ k ∈ Finset.range m, unitaryFactorError N s L k := by
      simp [unitaryBoostError, unitaryFactorError, Finset.sum_add_distrib, mul_add]
    rw [← Finset.sum_range_sub b m, hsum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    refine (unitary_factor_round_bound q hs w f excluded V factor k I c X ℓ hgrid hd hk' hc hε
      he hL hB hC hH hlip (ht k hk') (hcomp k hk')).trans_eq ?_
    dsimp only [M]
    ring
  have hlast := (abs_le.mp (hforget F fun J ↦
    (abs_of_nonneg (unitary_mark_depth_range law _ J).1).trans_le
      (unitary_mark_depth_range law _ J).2)).1
  rw [← hf] at hlast
  change unitaryMarkAverage q I c X F ≤ (2 ^ (d * Fintype.card α) + 1) * ε +
    M * unitaryBoostError N m s L
  linarith only [h0, hs', hlast]

end Manin
