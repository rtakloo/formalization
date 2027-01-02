import Manin.UnitaryMarkFinalSupport
import Manin.UnitaryMarkMarginals

/-! §34, v1 lines 7841–7860. On the full terminal law we remove the
omitted marks in the test. Only the surviving slots are used for the
comparison with the strong estimate. The mesh replacement is performed
on the full law, and collisions are counted before reinsertion. -/

namespace Manin

open NumberField Real Filter Topology
open scoped Classical nonZeroDivisors

variable {ι α κ : Type} [Fintype ι] [Fintype α] [Fintype κ]
    {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    {S : Finset ℕ} (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ)
    (W : UnitaryMarkWindows K S α) (A : UnitaryTuple q) (c : UnitaryLabels q)
    (X : ι → ℝ) (hs : ∀ i, UnitaryRaySupport (q i) S)

/-- Omit the last contact and allow any subset of the ordinary slots to
be omitted. The singleton and the full set give the two endpoint tests. -/
noncomputable def unitaryFinalOmitted (last : α) : Finset (Finset α) :=
  Finset.univ.filter fun D ↦ last ∈ D

theorem unitary_mark_final_omitted (last : α) (D : Finset α) :
    D ∈ unitaryFinalOmitted last ↔ last ∈ D := by
  simp [unitaryFinalOmitted]

/-- On the fully restored tuple, remove the omitted slots and evaluate the
test on the tuple with precisely the surviving slots restored. -/
noncomputable def unitaryFinalPartial (D : Finset α) (F : UnitaryTuple q → ℝ)
    (x : UnitaryMarkChoice W) : UnitaryTuple q → ℝ :=
  unitaryHitTest q (unitaryMarkSlice W (· ∈ D)) (fun a ↦ x a.val) F

private theorem final_divisor_prod (x : UnitaryMarkChoice W) (i : ι) :
    (unitaryMarkDivisor q W x i).val = ∏ j, (unitaryAtom q (W.place j (x j)) i).val := by
  symm
  refine Finset.prod_bij (fun j _ ↦ ⟨(x j).val, (unitary_mem_mark_primes W x).mpr ⟨j,rfl⟩⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ he ↦
      unitary_mark_injective W x (congrArg Subtype.val he)) ?_ ?_
  · intro p _
    obtain ⟨j, hj⟩ := (unitary_mem_mark_primes W x).mp p.property
    exact ⟨j, Finset.mem_univ _, Subtype.ext hj⟩
  · intro j _
    dsimp only
    rw [unitary_mark_place_at]

private theorem final_prod_split {M : Type} [CommMonoid M] (D : Finset α) (f : α → M) :
    ∏ a, f a = (∏ a : {a // a ∈ D}, f a.val) * ∏ a : {a // a ∉ D}, f a.val := by
  rw [← Finset.prod_subtype D (fun _ ↦ Iff.rfl) f,
    ← Finset.prod_subtype Dᶜ (fun _ ↦ Finset.mem_compl) f, Finset.prod_mul_prod_compl]

private theorem final_divisor_split (D : Finset α) (x : UnitaryMarkChoice W) :
    unitaryMarkDivisor q W x =
      unitaryTimes q (unitaryMarkDivisor q (unitaryMarkSlice W (· ∈ D)) (fun a ↦ x a.val))
        (unitaryMarkDivisor q (unitaryMarkSlice W (· ∉ D)) (fun a ↦ x a.val)) := by
  refine funext fun i ↦ Subtype.ext ?_
  change (unitaryMarkDivisor q W x i).val =
    (unitaryMarkDivisor q _ _ i).val * (unitaryMarkDivisor q _ _ i).val
  rw [final_divisor_prod, final_divisor_prod, final_divisor_prod]
  exact final_prod_split D (fun a ↦ (unitaryAtom q (W.place a (x a)) i).val)

private theorem final_partial_divided (D : Finset α) (F : UnitaryTuple q → ℝ)
    (hF : ∀ J, 0 ≤ F J) (x : UnitaryMarkChoice W) :
    let w := unitaryMarkSlice W (· ∈ D)
    let v := unitaryMarkSlice W (· ∉ D)
    unitaryMarkDivided q I W A c X (unitaryFinalPartial q W D F) x ≤
      unitaryMarkDivided q I v (unitaryMarkDivisor q w (fun a ↦ x a.val))
        (unitaryDivClass q A c) (unitaryDivScale q A X) (fun _ ↦ F) (fun b ↦ x b.val) := by
  intro w v
  let y : UnitaryMarkChoice w := fun a ↦ x a.val
  let z : UnitaryMarkChoice v := fun a ↦ x a.val
  have hd : unitaryMarkDivisor q W x =
      unitaryTimes q (unitaryMarkDivisor q w y) (unitaryMarkDivisor q v z) :=
    final_divisor_split q W D x
  have he := unitary_mark_prior_division q (unitaryMarkDivisor q w y)
    (unitaryDivClass q A c) (unitaryDivScale q A X) (unitaryMarkDivisor q v z)
  change unitaryMarkAverage q I (unitaryDivClass q (unitaryMarkDivisor q W x)
      (unitaryDivClass q A c)) (unitaryDivScale q (unitaryMarkDivisor q W x)
      (unitaryDivScale q A X))
    (unitaryMarkTest q W x (unitaryFinalPartial q W D F x)) ≤
    unitaryMarkAverage q I (unitaryDivClass q (unitaryMarkDivisor q v z)
      (unitaryDivClass q (unitaryMarkDivisor q w y) (unitaryDivClass q A c)))
      (unitaryDivScale q (unitaryMarkDivisor q v z)
        (unitaryDivScale q (unitaryMarkDivisor q w y) (unitaryDivScale q A X)))
      (unitaryMarkTest q v z F)
  rw [he.1, he.2, ← hd]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun J _ ↦ ?_) (Nat.cast_nonneg _)
  unfold unitaryMarkTest
  split
  · rename_i h
    have h' : ∀ p ∈ unitaryMarkPrimes v z, ¬ p ∣ unitaryTupleNorm q J := by
      intro p hp
      obtain ⟨b, hb⟩ := (unitary_mem_mark_primes v z).mp hp
      exact h p ((unitary_mem_mark_primes W x).mpr ⟨b.val, hb⟩)
    rw [if_pos h', hd]
    have ht : unitaryTimes q (unitaryTimes q (unitaryMarkDivisor q w y)
        (unitaryMarkDivisor q v z)) J =
        unitaryTimes q (unitaryMarkDivisor q w y) (unitaryTimes q (unitaryMarkDivisor q v z) J) :=
      funext fun i ↦ Subtype.ext (mul_assoc _ _ _)
    rw [ht]
    exact (unitary_hit_test_times q w y F _).le
  · split
    · exact hF _
    · exact le_rfl

/-- The only loss in moving to the surviving list is that the full test
also vanishes on collisions with omitted marks. Both empty lists are allowed. -/
theorem unitary_mark_final_partial (D : Finset α) (F : UnitaryTuple q → ℝ)
    (hF : ∀ J, 0 ≤ F J) :
    let w := unitaryMarkSlice W (· ∈ D)
    let v := unitaryMarkSlice W (· ∉ D)
    unitaryMarkLaw q I W A c X (unitaryFinalPartial q W D F) ≤
      ∑ y : UnitaryMarkChoice w, unitaryMarkProbability w y *
        unitaryMarkLaw q I v (unitaryMarkDivisor q w y)
          (unitaryDivClass q A c) (unitaryDivScale q A X) (fun _ ↦ F) := by
  intro w v
  let e : UnitaryMarkChoice W ≃ UnitaryMarkChoice w × UnitaryMarkChoice v :=
    Equiv.piEquivPiSubtypeProd (· ∈ D) (fun a ↦ ↥(W.window a))
  let G (p : UnitaryMarkChoice w × UnitaryMarkChoice v) :=
    unitaryMarkProbability w p.1 *
      (unitaryMarkProbability v p.2 * unitaryMarkDivided q I v (unitaryMarkDivisor q w p.1)
        (unitaryDivClass q A c) (unitaryDivScale q A X) (fun _ ↦ F) p.2)
  calc
    _ ≤ ∑ x : UnitaryMarkChoice W, G (e x) := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have hp : unitaryMarkProbability W x =
          unitaryMarkProbability w (e x).1 * unitaryMarkProbability v (e x).2 :=
        final_prod_split D (fun a ↦ 1 / (((x a).val : ℝ) * unitaryMarkM W a))
      dsimp only [G]
      rw [← mul_assoc, ← hp]
      exact mul_le_mul_of_nonneg_left (final_partial_divided q I W A c X D F hF x)
        (unitary_mark_probability_nonneg W x)
    _ = ∑ p, G p := Fintype.sum_equiv e _ _ fun _ ↦ rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [unitaryMarkLaw, Finset.mul_sum]
      exact Finset.sum_congr (by ext; simp) fun z _ ↦ rfl

variable {δ : ℝ} (mesh : UnitaryMarkMesh κ δ) (r : UnitaryMarkCells W mesh)
    {β : UnitaryPlace K → Type} [∀ b, Fintype (β b)] (w : UnitaryPlaceWeights β)
    (depth : ∀ J : UnitaryTuple q, (∀ b : ↥(unitaryActiveContacts q hs J), β b.val) → ℝ)

include hs in
/-- A partial restoration uses the restriction of the same sample on
the fully restored tuple. The fallback is outside the marked box. -/
noncomputable def unitaryFinalPartialDepth (D : Finset α) (x : UnitaryMarkChoice W)
    (J : UnitaryTuple q) (y : ∀ b : ↥(unitaryActiveContacts q hs J), β b.val) : ℝ :=
  let U := unitaryMarkSlice W (· ∈ D)
  if h : ∃ M, unitaryTimes q (unitaryMarkDivisor q U (fun a ↦ x a.val)) M = J ∧
      unitaryActiveContacts q hs M ⊆ unitaryActiveContacts q hs J then
    depth h.choose (unitaryRestrictSample (A := β) h.choose_spec.2 y)
  else 0

include hs in
private theorem final_partial_tail (D : Finset α) (x : UnitaryMarkChoice W)
    (J : UnitaryTuple q) (hf : unitaryFree q J) (hx : x ∈ unitaryMarkChoices q W J) (t : ℝ) :
    (∑ y : ∀ b : ↥(unitaryActiveContacts q hs J), β b.val,
      if t < unitaryFinalPartialDepth q W hs depth D x J y then
        ∏ b, w.weight b.val (y b) else 0) =
      unitaryFinalPartial q W D (unitaryDepthTest (unitaryContactDepthLaw q hs w depth) t) x J := by
  let U := unitaryMarkSlice W (· ∈ D)
  let z : UnitaryMarkChoice U := fun a ↦ x a.val
  obtain ⟨M, ⟨hM, _, hactive⟩, _⟩ := unitary_mark_deleted_contacts q hs U J hf z
    (fun a ↦ (unitary_mem_mark_choices q W J x).mp hx a.val)
  have h : ∃ M, unitaryTimes q (unitaryMarkDivisor q U z) M = J ∧
      unitaryActiveContacts q hs M ⊆ unitaryActiveContacts q hs J :=
    ⟨M, hM, hactive.symm ▸ Finset.filter_subset _ _⟩
  have he : ∃ M, unitaryTimes q (unitaryMarkDivisor q U z) M = J := ⟨M, hM⟩
  change _ = unitaryHitTest q U z (unitaryDepthTest (unitaryContactDepthLaw q hs w depth) t) J
  rw [unitaryHitTest, dif_pos he, unitary_times_inj q _ (he.choose_spec.trans h.choose_spec.1.symm)]
  have hy (y : ∀ b : ↥(unitaryActiveContacts q hs J), β b.val) :
      unitaryFinalPartialDepth q W hs depth D x J y =
        depth h.choose (unitaryRestrictSample (A := β) h.choose_spec.2 y) := by
    dsimp only [unitaryFinalPartialDepth]
    split
    · rfl
    · rename_i hn
      exact (hn h).elim
  simp_rw [hy]
  simpa only [ite_mul, one_mul, zero_mul, unitaryDepthTest, unitaryContactDepthLaw] using
    unitary_restrict_sample_sum w h.choose_spec.2
      (fun y ↦ if t < depth h.choose y then (1 : ℝ) else 0)

include hs in
/-- The omitted sets can range over all subsets or just those containing
the last contact. Each realization contributes at most once. -/
noncomputable def unitaryFinalBadDepth (T : Finset (Finset α)) (t : ℝ)
    (x : UnitaryMarkChoice W) (J : UnitaryTuple q) : ℝ :=
  ∑ y : ∀ b : ↥(unitaryActiveContacts q hs J), β b.val,
    if ∃ D ∈ T, t < unitaryFinalPartialDepth q W hs depth D x J y then
      ∏ b, w.weight b.val (y b) else 0

include hs in
private theorem final_depth_union (T : Finset (Finset α)) (t : ℝ)
    (x : UnitaryMarkChoice W) (J : UnitaryTuple q) (hf : unitaryFree q J)
    (hx : x ∈ unitaryMarkChoices q W J) :
    unitaryFinalBadDepth q W hs w depth T t x J ≤ ∑ D ∈ T,
      unitaryFinalPartial q W D (unitaryDepthTest (unitaryContactDepthLaw q hs w depth) t) x J := by
  simp_rw [← final_partial_tail q W hs w depth _ x J hf hx t]
  rw [unitaryFinalBadDepth, Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  have hn : 0 ≤ ∏ b, w.weight b.val (y b) := Finset.prod_nonneg fun b _ ↦ w.nonneg _ _
  let f (D : Finset α) := if t < unitaryFinalPartialDepth q W hs depth D x J y then
      ∏ b, w.weight b.val (y b) else (0 : ℝ)
  have hf' (D : Finset α) (_ : D ∈ T) : 0 ≤ f D := by
    unfold f
    split
    · exact hn
    · exact le_rfl
  change _ ≤ ∑ D ∈ T, f D
  split
  · rename_i h
    obtain ⟨D, hD, hd⟩ := h
    refine le_trans ?_ (Finset.single_le_sum hf' hD)
    unfold f
    rw [if_pos hd]
  · exact Finset.sum_nonneg hf'


include hs in
/-- Count every excluded-support collision before the zero-valued
reinsertion test. At all other choices count the union of depth failures. -/
noncomputable def unitaryFinalException (T : Finset (Finset α)) (t : ℝ)
    (M : (α → ℝ × κ) → UnitaryTuple q → ℕ) : ℝ :=
  ∑ x : UnitaryMarkChoice W, unitaryMarkProbability W x *
    unitaryMarkAverage q I (unitaryDivClass q A c) (unitaryMarkMeshScale W mesh q A X r x)
      (fun J ↦ if ∃ a, (x a).val ∣ M (unitaryFinalIndex mesh W r x) J then 1
        else unitaryMarkTest q W x (unitaryFinalBadDepth q W hs w depth T t x) J)

include hs in
/-- On the same full mesh law, compare the joint event to the sum of its
partial restoration tests and the pre-reinsertion collision probability. -/
theorem unitary_mark_final_exception_union (hclass : UnitaryMarkDivisions q W)
    (T : Finset (Finset α)) (t : ℝ)
    (M : (α → ℝ × κ) → UnitaryTuple q → ℕ) :
    unitaryFinalException q I W A c X hs mesh r w depth T t M ≤
      (∑ x : UnitaryMarkChoice W, unitaryMarkProbability W x *
        unitaryFinalSupportCollision mesh W r q I A c X M x) +
      ∑ D ∈ T, unitaryMarkMeshLaw W mesh q I A c X r
        (unitaryFinalPartial q W D (unitaryDepthTest (unitaryContactDepthLaw q hs w depth) t)) := by
  let F := unitaryDepthTest (unitaryContactDepthLaw q hs w depth) t
  unfold unitaryFinalException unitaryMarkMeshLaw
  rw [Finset.sum_comm (s := T), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← Finset.mul_sum, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (unitary_mark_probability_nonneg W x)
  unfold unitaryFinalSupportCollision unitaryMarkMeshDivided
  rw [(hclass x).1 (unitaryDivClass q A c)]
  unfold unitaryMarkAverage
  rw [← Finset.sum_div, ← add_div, Finset.sum_comm (s := T), ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun J hJ ↦ ?_
  have hn (D : Finset α) (R : UnitaryTuple q) : 0 ≤ unitaryFinalPartial q W D F x R := by
    unfold unitaryFinalPartial unitaryHitTest
    split
    · exact (unitary_mark_depth_range _ _ _).1
    · exact le_rfl
  by_cases hc : ∃ a, (x a).val ∣ M (unitaryFinalIndex mesh W r x) J
  · rw [if_pos hc, if_pos hc]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun D _ ↦ by
      unfold unitaryMarkTest
      split
      · exact hn D _
      · exact le_rfl)
  rw [if_neg hc, if_neg hc, zero_add]
  by_cases hp : ∀ p ∈ unitaryMarkPrimes W x, ¬ p ∣ unitaryTupleNorm q J
  · unfold unitaryMarkTest
    simp only [if_pos hp]
    let R := unitaryTimes q (unitaryMarkDivisor q W x) J
    have hf : unitaryFree q R :=
      (unitary_prescription_free q hs (unitary_mark_eligible W x) _
        (unitary_mark_linear W x) J).mpr ⟨(Finset.mem_filter.mp hJ).2, hp⟩
    have hx : x ∈ unitaryMarkChoices q W R :=
      (unitary_mem_mark_choices q W R x).mpr ((unitary_mark_hits q W x R).mp
        ((unitary_prescription_dvd q hs (unitary_mark_eligible W x) _
          (unitary_mark_linear W x) R).mp
            ((unitary_times_exists q (unitaryMarkDivisor q W x) R).mpr ⟨J,rfl⟩)))
    exact final_depth_union q W hs w depth T t x R hf hx
  · simp only [unitaryMarkTest, if_neg hp, Finset.sum_const_zero, le_refl]

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {N : ℕ} {block : α → ℕ} (g : UnitaryFixed E S N block)
    {σ : Type} [Fintype σ] (ℓ : σ → (ι → ℝ) →L[ℝ] ℝ)
    {ζ : ℝ} {a b : ι → ℝ}
    (h : ∀ i, 2 ≤ Module.finrank ℚ (K i) → NarrowGRS (q i))
    (hp : ∀ i, 2 ≤ Module.finrank ℚ (K i) → 0 < fullZetaResidue (K i))
    (hi : ∀ i, UnitaryInterval (I i) (a i) (b i))

/-- The unmarked strong estimate for the given depth law on all
half-margin boxes. -/
def UnitaryTerminalStrong (law : UnitaryDepthLaw (UnitaryTuple q)) (N : ℕ) (ζ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ (c : UnitaryLabels q) (X : ι → ℝ),
    UnitaryMargins ℓ (ζ / 2) (exp L) X →
    unitaryMarkAverage q I c X (unitaryDepthTest law (L ^ unitaryScaleBeta N)) ≤ ε

private theorem final_partial_bound {a b d ε : ℝ} (h₁ : a ≤ ε) (h₂ : d ≤ ε)
    (h₃ : -(d + ε) ≤ a - b) : b ≤ 3 * ε := by
  linarith only [h₁, h₂, h₃]

private theorem final_mesh_bound {a b c δ ε C : ℝ} (h₁ : a ≤ 3 * ε)
    (h₂ : b - a ≤ ε) (h₃ : -(C * δ + ε) ≤ b - c) : c ≤ C * δ + 5 * ε := by
  linarith only [h₁, h₂, h₃]

private theorem final_surviving_average {ε : ℝ} (F : UnitaryTuple q → ℝ)
    (D : Finset α) (hn : ∀ a, ((unitaryMarkSlice W (· ∈ D)).window a).Nonempty)
    (hbound : ∀ y : UnitaryMarkChoice (unitaryMarkSlice W (· ∈ D)),
      let v := unitaryMarkSlice W (· ∉ D)
      let P := unitaryMarkDivisor q (unitaryMarkSlice W (· ∈ D)) y
      unitaryMarkLaw q I v P (unitaryDivClass q A c) (unitaryDivScale q A X) (fun _ ↦ F) ≤ ε)
    (hpos : ∀ J, 0 ≤ F J) :
    unitaryMarkLaw q I W A c X (unitaryFinalPartial q W D F) ≤ ε := by
  apply (unitary_mark_final_partial q I W A c X D F hpos).trans
  let u := unitaryMarkSlice W (· ∈ D)
  calc
    _ ≤ ∑ y : UnitaryMarkChoice u, unitaryMarkProbability u y * ε :=
      Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hbound y)
        (unitary_mark_probability_nonneg u y)
    _ = ε := by
      rw [← Finset.sum_mul]
      suffices hsum : ∑ i : UnitaryMarkChoice u, unitaryMarkProbability u i = 1 by
        rw [hsum, one_mul]
      convert unitary_mark_probability_sum u hn using 2
      exact Finset.ext fun _ ↦ by simp

include hs in
private theorem final_surviving_bound {ε : ℝ}
    (F : UnitaryTuple q → ℝ) (hF : ∀ J, |F J| ≤ 1)
    (hn : ∀ a, (W.window a).Nonempty)
    (hr : ∀ x, |unitaryMarkRatio q I W A c X x - 1| ≤ ε)
    (hd : unitaryMarkL1 q I W (unitaryDivClass q A c) (unitaryDivScale q A X) ≤ ε)
    (ht : unitaryMarkAverage q I (unitaryDivClass q A c) (unitaryDivScale q A X) F ≤ ε) :
    unitaryMarkLaw q I W A c X (fun _ ↦ F) ≤ 3 * ε :=
  final_partial_bound ht hd
    (abs_le.mp (unitary_mark_fixed_unmarked q I W A c X hs hn F hF hr)).1

include hs in
private theorem final_slice_margins (hz : 0 < ζ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ W : UnitaryMarkWindows K S α,
      (∀ a, W.window a = unitaryFixedSlot g L ((1 - unitaryScaleBeta N) * log L) a) →
      ∀ (D : α → Prop) [_inst : Fintype {a // D a}], let v := unitaryMarkSlice W D
        (∀ a, (v.window a).Nonempty) ∧
        ∀ X : ι → ℝ, UnitaryMargins ℓ ζ (exp L) X →
          ∀ x : UnitaryMarkChoice v, UnitaryMargins ℓ (ζ / 2) (exp L)
            (unitaryDivScale q (unitaryMarkDivisor q v x) X) := by
  filter_upwards [unitary_mark_final_scales q hs g ℓ hz he] with L hL
  intro W hw D inst v
  have heq : inst = Subtype.fintype D := Subsingleton.elim _ _
  subst inst
  obtain ⟨hn, _, _, hdiv⟩ := hL W hw D
  exact ⟨hn, fun X hx ↦ (hdiv X hx).1⟩

include hs h hp hi in
private theorem final_slice_arithmetic (hz : 0 < ζ) (T : ι → ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ W : UnitaryMarkWindows K S α,
      (∀ a, W.window a = unitaryFixedSlot g L ((1 - unitaryScaleBeta N) * log L) a) →
      ∀ (D : α → Prop) [_inst : Fintype {a // D a}], let v := unitaryMarkSlice W D
        (∀ a, (v.window a).Nonempty) ∧
        ∀ (c : UnitaryLabels q) (X : ι → ℝ), UnitaryMargins ℓ ζ (exp L) X →
          (∀ x : UnitaryMarkChoice v, T ≤ unitaryDivScale q (unitaryMarkDivisor q v x) X) ∧
          unitaryMarkL1 q I v c X ≤ ε := by
  obtain ⟨U, d, hd, hU⟩ := unitary_mark_moments_uniform q I h hp hi hs he
  have htop : Tendsto (fun L ↦ exp L ^ (ζ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hz)).comp tendsto_exp_atTop
  have hlarge := Filter.eventually_all.mpr fun i ↦
    htop.eventually (eventually_ge_atTop ((T ⊔ U) i))
  filter_upwards [unitary_mark_final_scales q hs g ℓ hz hd, hlarge] with L hL hlarge'
  intro W hw D inst v
  have heq : inst = Subtype.fintype D := Subsingleton.elim _ _
  subst inst
  obtain ⟨hn, hm, hl, hdiv⟩ := hL W hw D
  refine ⟨hn, fun c X hx ↦ ?_⟩
  obtain ⟨hsingle, hpair⟩ := hdiv X hx
  have hs' (z : UnitaryMarkChoice v) : T ⊔ U ≤
      unitaryDivScale q (unitaryMarkDivisor q v z) X :=
    fun i ↦ (hlarge' i).trans ((hsingle z).1 i).1
  have hmoment := hU (α := {a // D a}) v c X hn hm hl (fun z ↦ le_sup_right.trans (hs' z))
    (fun z z' i ↦ ((le_sup_right : U ≤ T ⊔ U) i).trans
      ((hlarge' i).trans ((hpair z z').1 i).1))
  exact ⟨fun z ↦ le_sup_left.trans (hs' z), hmoment.2.2.2⟩

include hs h hp hi in
/-- The full exact prime law has small partial tails. The omitted primes
are fixed before using the unmarked estimate and the surviving-list
comparison. The threshold is common to all omitted subsets. -/
theorem unitary_mark_final_partial_exact (hz : 0 < ζ) (law : UnitaryDepthLaw (UnitaryTuple q))
    (hstrong : UnitaryTerminalStrong q I ℓ law N ζ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ W : UnitaryMarkWindows K S α,
      (∀ a, W.window a = unitaryFixedSlot g L ((1 - unitaryScaleBeta N) * log L) a) →
      ∀ (A : UnitaryTuple q) (c : UnitaryLabels q) (X : ι → ℝ),
        UnitaryMargins ℓ ζ (exp L) (unitaryDivScale q A X) →
        ∀ D : Finset α, unitaryMarkLaw q I W A c X
          (unitaryFinalPartial q W D (unitaryDepthTest law (L ^ unitaryScaleBeta N))) ≤ 3 * ε := by
  obtain ⟨B, hB⟩ := unitary_mark_ratio_uniform q I hs h hp hi he
  filter_upwards [final_slice_margins q hs g ℓ hz he,
    final_slice_arithmetic q I hs g ℓ h hp hi (half_pos hz) B he, hstrong ε he]
    with L hL harith hdepth
  intro W hw A c X hx D
  let F := unitaryDepthTest law (L ^ unitaryScaleBeta N)
  let u := unitaryMarkSlice W (· ∈ D)
  let v := unitaryMarkSlice W (· ∉ D)
  obtain ⟨hn, hdiv⟩ := hL W hw (· ∈ D) (_inst := inferInstanceAs (Fintype {a // a ∈ D}))
  obtain ⟨hv, hsurvive⟩ := harith W hw (· ∉ D) (_inst := inferInstanceAs (Fintype {a // a ∉ D}))
  refine final_surviving_average q I W A c X F D hn ?_
    (fun J ↦ (unitary_mark_depth_range law _ J).1)
  intro y
  let P := unitaryMarkDivisor q u y
  let c' := unitaryDivClass q P (unitaryDivClass q A c)
  let X' := unitaryDivScale q P (unitaryDivScale q A X)
  have hy : UnitaryMargins ℓ (ζ / 2) (exp L) X' := hdiv (unitaryDivScale q A X) hx y
  obtain ⟨hsingle, hL1⟩ := hsurvive c' X' hy
  exact final_surviving_bound q I v P (unitaryDivClass q A c) (unitaryDivScale q A X)
    hs F (fun J ↦ (abs_of_nonneg (unitary_mark_depth_range law _ J).1).trans_le
      (unitary_mark_depth_range law _ J).2) hv (fun z ↦ hB P (unitaryMarkDivisor q v z)
        (unitaryDivClass q A c) (unitaryDivScale q A X) (hsingle z))
    hL1 (hdepth c' X' hy)

private theorem final_all_divisor (x : UnitaryMarkChoice W) :
    unitaryMarkDivisor q W x =
      unitaryMarkDivisor q (unitaryMarkSlice W (fun _ ↦ True)) (fun a ↦ x a.val) := by
  refine funext fun i ↦ Subtype.ext ?_
  rw [final_divisor_prod, final_divisor_prod]
  exact (Fintype.prod_equiv (Equiv.subtypeUnivEquiv (p := fun _ : α ↦ True) (fun _ ↦ trivial))
    (fun a ↦ (unitaryAtom q (W.place a.val (x a.val)) i).val)
    (fun a ↦ (unitaryAtom q (W.place a (x a)) i).val) (fun _ ↦ rfl)).symm

private theorem final_all_L1 :
    unitaryMarkL1 q I W c X = unitaryMarkL1 q I (unitaryMarkSlice W (fun _ ↦ True)) c X := by
  let v := unitaryMarkSlice W (fun _ ↦ True)
  have heq : unitaryMarkDensity v q = unitaryMarkDensity W q := by
    funext J
    exact Fintype.prod_equiv (Equiv.subtypeUnivEquiv (p := fun _ : α ↦ True) (fun _ ↦ trivial))
      (fun a ↦ (unitaryMarkN q v J a : ℝ) / unitaryMarkM v a)
      (fun a ↦ (unitaryMarkN q W J a : ℝ) / unitaryMarkM W a) (fun _ ↦ rfl)
  unfold unitaryMarkL1
  rw [← heq]

private theorem final_mesh_transfer {C ε : ℝ}
    (law : UnitaryDepthLaw (UnitaryTuple q)) (t : ℝ)
    (hL1 : unitaryMarkL1 q I W (unitaryDivClass q A c) (unitaryDivScale q A X) ≤ ε)
    (hfixed : ∀ F : UnitaryMarkChoice W → UnitaryTuple q → ℝ, (∀ x J, |F x J| ≤ 1) →
      |unitaryMarkedMeasure q I W (unitaryDivClass q A c) (unitaryDivScale q A X) F -
        unitaryMarkLaw q I W A c X F| ≤ ε)
    (hmesh : ∀ F : UnitaryMarkChoice W → UnitaryTuple q → ℝ, (∀ x J, |F x J| ≤ 1) →
      |unitaryMarkedMeasure q I W (unitaryDivClass q A c) (unitaryDivScale q A X) F -
        unitaryMarkMeshLaw W mesh q I A c X r F| ≤ C * δ + ε)
    (hex : ∀ D : Finset α, unitaryMarkLaw q I W A c X
      (unitaryFinalPartial q W D (unitaryDepthTest law t)) ≤ 3 * ε) :
    (∀ G : UnitaryTuple q → ℝ, (∀ J, |G J| ≤ 1) →
      |unitaryMarkAverage q I (unitaryDivClass q A c) (unitaryDivScale q A X) G -
        unitaryMarkMeshLaw W mesh q I A c X r (fun _ ↦ G)| ≤ C * δ + 2 * ε) ∧
    ∀ D : Finset α, unitaryMarkMeshLaw W mesh q I A c X r
      (unitaryFinalPartial q W D (unitaryDepthTest law t)) ≤ C * δ + 5 * ε := by
  constructor
  · intro G hG
    refine (abs_sub_le _ (unitaryMarkedMeasure q I W (unitaryDivClass q A c)
      (unitaryDivScale q A X) (fun _ ↦ G)) _).trans ?_
    rw [abs_sub_comm (unitaryMarkAverage q I _ _ G)]
    exact (add_le_add ((unitary_mark_forget_error q I W _ _ G hG).trans hL1)
      (hmesh (fun _ ↦ G) (fun _ ↦ hG))).trans_eq (by ring)
  intro D
  let F := unitaryFinalPartial q W D (unitaryDepthTest law t)
  have hF : ∀ x J, |F x J| ≤ 1 := by
    intro x J
    unfold F unitaryFinalPartial unitaryHitTest
    split
    · exact (abs_of_nonneg (unitary_mark_depth_range law _ _).1).trans_le
        (unitary_mark_depth_range law _ _).2
    · simp
  exact final_mesh_bound (hex D) (abs_le.mp (hfixed F hF)).2 (abs_le.mp (hmesh F hF)).1

include hs h hp hi in
/-- The exact tests depend on the full prime choice. Compare all of them
with the same full marked measure and the same frozen mesh. -/
theorem unitary_mark_final_partial_mesh (hz : 0 < ζ) (law : UnitaryDepthLaw (UnitaryTuple q))
    (hstrong : UnitaryTerminalStrong q I ℓ law N ζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ W : UnitaryMarkWindows K S α,
        (∀ a, W.window a = unitaryFixedSlot g L ((1 - unitaryScaleBeta N) * log L) a) →
        (∀ a, (W.window a).Nonempty) ∧
        ∀ (A : UnitaryTuple q) (c : UnitaryLabels q) (X : ι → ℝ),
          UnitaryMargins ℓ ζ (exp L) (unitaryDivScale q A X) →
          ∀ (δ : ℝ) (mesh : UnitaryMarkMesh κ δ) (r : UnitaryMarkCells W mesh),
            0 ≤ δ → δ ≤ 1 →
            0 < unitaryPopulation q I (unitaryFree q) (unitaryDivClass q A c)
              (unitaryDivScale q A X) ∧
            (∀ G : UnitaryTuple q → ℝ, (∀ J, |G J| ≤ 1) →
              |unitaryMarkAverage q I (unitaryDivClass q A c) (unitaryDivScale q A X) G -
                unitaryMarkMeshLaw W mesh q I A c X r (fun _ ↦ G)| ≤ C * δ + 2 * ε) ∧
            ∀ D : Finset α, unitaryMarkMeshLaw W mesh q I A c X r
              (unitaryFinalPartial q W D (unitaryDepthTest law (L ^ unitaryScaleBeta N))) ≤
              C * δ + 5 * ε := by
  obtain ⟨C, hC, hmesh⟩ := unitary_mark_mesh_marked (α := α) (κ := κ) q I hs h hp hi
  refine ⟨C, hC, fun ε he ↦ ?_⟩
  obtain ⟨T, hT⟩ := hmesh ε he
  obtain ⟨U, hU⟩ := unitary_mark_fixed_uniform (α := α) q I hs h hp hi he
  obtain ⟨P, hP⟩ := eventually_atTop.mp (unitary_scalar_lower q I h hp hi hs)
  have htop₀ : Tendsto (fun L ↦ exp L ^ ζ) atTop atTop :=
    (tendsto_rpow_atTop hz).comp tendsto_exp_atTop
  have hpop : ∀ᶠ L in atTop, P ≤ (fun _ ↦ exp L ^ ζ) :=
    Filter.eventually_all.mpr fun i ↦ htop₀.eventually (eventually_ge_atTop (P i))
  filter_upwards [unitary_mark_final_partial_exact q I hs g ℓ h hp hi hz law hstrong he,
    final_slice_arithmetic q I hs g ℓ h hp hi hz (T ⊔ U) he, hpop] with L hex harith hpop'
  intro W hw
  obtain ⟨hn, hdiv⟩ := harith W hw (fun _ ↦ True)
    (_inst := inferInstanceAs (Fintype {a : α // True}))
  have hn' : ∀ a, (W.window a).Nonempty := fun a ↦ hn ⟨a, trivial⟩
  refine ⟨hn', fun A c X hx δ mesh r hd hd' ↦ ?_⟩
  obtain ⟨hsingle, hL1⟩ := hdiv (unitaryDivClass q A c) (unitaryDivScale q A X) hx
  have hs' (x : UnitaryMarkChoice W) : T ⊔ U ≤
      unitaryDivScale q (unitaryMarkDivisor q W x) (unitaryDivScale q A X) := by
    rw [final_all_divisor]
    exact hsingle (fun a ↦ x a.val)
  have hmesh' := hT W δ mesh r A c X hd hd' hn' (fun x ↦ le_sup_left.trans (hs' x))
  have hfixed := (hU W A c X hn' (fun x ↦ le_sup_right.trans (hs' x))).1
  rw [← final_all_L1] at hL1
  refine ⟨?_, final_mesh_transfer q I W A c X mesh r law _ hL1 hfixed hmesh'
    (hex W hw A c X hx)⟩
  have hvolume := unitary_volume_pos (X := unitaryDivScale q A X) fun i ↦
    (rpow_pos_of_pos (exp_pos L) ζ).trans_le (hx.1 i).1
  exact (mul_pos (half_pos (unitary_scalar_pos q I hp hi S)) hvolume).trans
    (hP _ (fun i ↦ (hpop' i).trans (hx.1 i).1) _)

include hs h hp hi in
/-- Uniform in the admissible scales, ray classes and bounded excluded
products. Fixing the mesh first allows the collision constant to depend
on that mesh. The same full cells serve all partial restorations. -/
theorem unitary_mark_final_exception (ht : UnitaryChebotarev) (hz : 0 < ζ)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) {R : ℝ} (hR : 0 ≤ R)
    (hstrong : UnitaryTerminalStrong q I ℓ (unitaryContactDepthLaw q hs w depth) N ζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ W : UnitaryMarkWindows K S α,
        (∀ a, W.window a = unitaryFixedSlot g L ((1 - unitaryScaleBeta N) * log L) a) →
        UnitaryMarkDivisions q W →
        (∀ a, (W.window a).Nonempty) ∧
        ∃ (r : UnitaryMarkCells W mesh) (c₀ : ℝ), 0 < c₀ ∧
          (∀ a p, UnitaryMeshBlock g L ((1 - unitaryScaleBeta N) * log L) a (r.base a p) ∧
            p.val ∈ unitaryFinalCell E S mesh (r.base a p) (r.cell a p) ∧
            unitaryFinalCell E S mesh (r.base a p) (r.cell a p) ⊆ W.window a ∧
            UnitaryFinalContact g mesh L c₀ a (r.base a p) (r.cell a p)) ∧
          ∀ (A : UnitaryTuple q) (c : UnitaryLabels q) (X : ι → ℝ),
            UnitaryMargins ℓ ζ (exp L) (unitaryDivScale q A X) →
            0 < unitaryPopulation q I (unitaryFree q) (unitaryDivClass q A c)
              (unitaryDivScale q A X) ∧
            (∀ G : UnitaryTuple q → ℝ, (∀ J, |G J| ≤ 1) →
              |unitaryMarkAverage q I (unitaryDivClass q A c) (unitaryDivScale q A X) G -
                unitaryMarkMeshLaw W mesh q I A c X r (fun _ ↦ G)| ≤ C * δ + 2 * ε) ∧
            ∀ (M : (α → ℝ × κ) → UnitaryTuple q → ℕ),
              (∀ x : UnitaryMarkChoice W, ∀ J ∈ (unitaryBoxes q I (unitaryDivClass q A c)
                (unitaryMarkMeshScale W mesh q A X r x)).filter (unitaryFree q),
                let m := M (unitaryFinalIndex mesh W r x) J
                0 < m ∧ (m : ℝ) ≤ exp (R * L) ∧ unitaryTupleNorm q J ∣ m) →
              ∀ T : Finset (Finset α),
                unitaryFinalException q I W A c X hs mesh r w depth T (L ^ unitaryScaleBeta N) M ≤
                  ε + (T.card : ℝ) * (C * δ + 5 * ε) := by
  obtain ⟨C, hc, hpartial⟩ := unitary_mark_final_partial_mesh (κ := κ) q I hs g ℓ h hp hi
    hz _ hstrong
  obtain ⟨c₀, hc₀, hcell⟩ := unitary_mesh_contact ht g mesh.left mesh.right
    mesh.lower mesh.strict mesh.upper
  refine ⟨C, hc, fun ε he ↦ ?_⟩
  have hdecay := unitary_final_collision_decay (Fintype.card α) (unitary_beta_range N).1 c₀ R
  filter_upwards [hpartial ε he, hcell, hdecay.eventually (gt_mem_nhds he),
    eventually_ge_atTop (1 : ℝ)] with L hL hcellL hsmall hl
  intro W hw hclass
  let t := (1 - unitaryScaleBeta N) * log L
  have hpos : 0 ≤ t := mul_nonneg (sub_nonneg.mpr (unitary_beta_range N).2.le) (log_nonneg hl)
  obtain ⟨r, hr⟩ := unitary_mark_mesh_slots W mesh g L id (fun _ ↦ t) hw
  have hr' (a : α) (p : ↥(W.window a)) :
      UnitaryMeshBlock g L t a (r.base a p) ∧
      p.val ∈ unitaryFinalCell E S mesh (r.base a p) (r.cell a p) ∧
      unitaryFinalCell E S mesh (r.base a p) (r.cell a p) ⊆ W.window a ∧
      UnitaryFinalContact g mesh L c₀ a (r.base a p) (r.cell a p) :=
    ⟨(hr a p).1, (hr a p).2.1, (hr a p).2.2, hcellL t hpos le_rfl a _ (hr a p).1 _⟩
  obtain ⟨hn, hbound⟩ := hL W hw
  refine ⟨hn, r, c₀, hc₀, hr', fun A c X hx ↦ ?_⟩
  obtain ⟨hpop, hmesh, htail⟩ := hbound A c X hx δ mesh r hd hd'
  refine ⟨hpop, hmesh, fun M hM T ↦ ?_⟩
  apply (unitary_mark_final_exception_union q I W A c X hs mesh r w depth hclass T _ M).trans
  refine add_le_add ?_ ?_
  · exact (unitary_mark_final_support_collision mesh W r q I g id hr' hn hc₀ hR hl
      A c X M (fun x J hJ ↦ ⟨(hM x J hJ).1, (hM x J hJ).2.1⟩)).trans (le_of_lt hsmall)
  · exact (Finset.sum_le_sum fun D _ ↦ htail D).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])

end Manin
