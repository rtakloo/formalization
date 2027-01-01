import Manin.BigQuotient
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.OfFn

/-! §12.1. The group-theoretic word quotient and the product to P ∖ G.
Here Q i models the minimal parabolic at position i. No geometric properties
of the quotient or of the boundary sets are asserted. -/
namespace Manin

variable {G : Type*} [Group G] {n : ℕ}

/-- In the ordered product of a changed word only the two end factors survive. -/
theorem schubert_word_telescope (x : Fin n → G) (b : Fin (n+1) → G) :
    (List.ofFn fun i : Fin n => (b i.castSucc)⁻¹ * x i * b i.succ).prod =
      (b 0)⁻¹ * (List.ofFn x).prod * b (Fin.last n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons]
    refine (congrArg (fun z => (b 0)⁻¹ * x 0 * b (Fin.succ 0) * z)
      (ih (fun i => x i.succ) (fun i => b i.succ))).trans ?_
    simp [mul_assoc]

variable {B P : Subgroup G} {Q : Fin n → Subgroup G}

noncomputable def schubertWordProd (x : ∀ i, Q i) : G :=
  (List.ofFn fun i => (x i : G)).prod

/-- Transitions include a left multiplier at the first position and have
trivial multiplier at the rightmost endpoint. -/
noncomputable def schubertWordRel (B : Subgroup G) (Q : Fin n → Subgroup G) :
    Setoid (∀ i, Q i) where
  r x y := ∃ b : Fin (n+1) → B, b (Fin.last n) = 1 ∧
    ∀ i, (y i : G) = (b i.castSucc : G)⁻¹ * (x i : G) * (b i.succ : G)
  iseqv := by
    constructor
    · intro x
      exact ⟨fun _ => 1, rfl, fun i => by simp⟩
    · rintro x y ⟨b, hb, h⟩
      refine ⟨fun i => (b i)⁻¹, by simp [hb], fun i => ?_⟩
      simp [h i, mul_assoc]
    · rintro x y z ⟨b, hb, h⟩ ⟨c, hc, k⟩
      refine ⟨fun i => b i * c i, by simp [hb, hc], fun i => ?_⟩
      simp [k i, h i, mul_assoc]

abbrev SchubertWord (B : Subgroup G) (Q : Fin n → Subgroup G) :=
  Quotient (schubertWordRel B Q)

theorem schubert_transition (hQ : ∀ i, B ≤ Q i) (x : ∀ i, Q i)
    (b : Fin (n+1) → B) (hb : b (Fin.last n) = 1) :
    ∃ y : ∀ i, Q i, (∀ i, (y i : G) =
      (b i.castSucc : G)⁻¹ * (x i : G) * (b i.succ : G)) ∧
      Quotient.mk (schubertWordRel B Q) y = Quotient.mk (schubertWordRel B Q) x := by
  let y : ∀ i, Q i := fun i =>
    ⟨(b i.castSucc : G)⁻¹ * (x i : G) * (b i.succ : G),
      (Q i).mul_mem ((Q i).mul_mem ((Q i).inv_mem (hQ i (b i.castSucc).property))
        (x i).property) (hQ i (b i.succ).property)⟩
  refine ⟨y, fun _ => rfl, ?_⟩
  symm
  apply Quotient.sound
  exact ⟨b, hb, fun _ => rfl⟩

theorem schubert_product_invariant (hP : B ≤ P) {x y : ∀ i, Q i}
    (h : schubertWordRel B Q x y) :
    bigProjection P (schubertWordProd x) = bigProjection P (schubertWordProd y) := by
  obtain ⟨b, hb, hxy⟩ := h
  have he : schubertWordProd y = (b 0 : G)⁻¹ * schubertWordProd x *
      (b (Fin.last n) : G) := by
    unfold schubertWordProd
    simp_rw [hxy]
    exact schubert_word_telescope (fun i => (x i : G)) (fun i => (b i : G))
  rw [he, hb, Subgroup.coe_one, mul_one]
  exact (big_projection_mul P ⟨_, hP (B.inv_mem (b 0).property)⟩ _).symm

noncomputable def schubertWordMap (hP : B ≤ P) (Q : Fin n → Subgroup G) :
    SchubertWord B Q → BigQuotient P :=
  Quotient.lift (s := schubertWordRel B Q) (fun x => bigProjection P (schubertWordProd x))
    (fun _ _ h => schubert_product_invariant hP h)

theorem schubert_word_map (hP : B ≤ P) (x : ∀ i, Q i) :
    schubertWordMap hP Q (Quotient.mk (schubertWordRel B Q) x) =
      bigProjection P (schubertWordProd x) := rfl

/-- Membership of the i-th representative in B is independent of the word. -/
noncomputable def schubertBoundary (B : Subgroup G) (Q : Fin n → Subgroup G)
    (i : Fin n) : Set (SchubertWord B Q) :=
  {z | Quotient.lift (s := schubertWordRel B Q) (fun x => (x i : G) ∈ B) (by
    rintro x y ⟨b, _, h⟩
    apply propext
    change (x i : G) ∈ B ↔ (y i : G) ∈ B
    rw [h i, B.mul_mem_cancel_right (b i.succ).property,
      B.mul_mem_cancel_left (B.inv_mem (b i.castSucc).property)]) z}

theorem schubert_boundary_mk (B : Subgroup G) (x : ∀ i, Q i) (i : Fin n) :
    Quotient.mk (schubertWordRel B Q) x ∈ schubertBoundary B Q i ↔ (x i : G) ∈ B :=
  Iff.rfl

/-- Right translation on P ∖ G requires no normality assumption. -/
noncomputable def schubertCosetRight (P : Subgroup G) (a : G) :
    BigQuotient P → BigQuotient P :=
  Quotient.map (sa := QuotientGroup.rightRel P) (sb := QuotientGroup.rightRel P)
    (fun x => x * a) (by
      intro x y h
      apply QuotientGroup.rightRel_apply.mpr
      simpa [mul_assoc] using (QuotientGroup.rightRel_apply.mp h))

theorem schubert_coset_right_one (P : Subgroup G) (z : BigQuotient P) :
    schubertCosetRight P 1 z = z := by
  induction z using Quotient.inductionOn with
  | _ x => exact congrArg (bigProjection P) (mul_one x)

theorem schubert_coset_right_mul (P : Subgroup G) (a b : G) (z : BigQuotient P) :
    schubertCosetRight P b (schubertCosetRight P a z) = schubertCosetRight P (a*b) z := by
  induction z using Quotient.inductionOn with
  | _ x => exact congrArg (bigProjection P) (mul_assoc x a b)

section PositiveLength

variable {d : ℕ} {R : Fin (d+1) → Subgroup G} (hR : ∀ i, B ≤ R i)

noncomputable def schubertLastMul (hR : ∀ i, B ≤ R i) (a : B) (x : ∀ i, R i) : ∀ i, R i :=
  fun i => ⟨(x i : G) * (if i = Fin.last d then (a : G) else 1),
    (R i).mul_mem (x i).property (by
      split
      · exact hR i a.property
      · exact (R i).one_mem)⟩

theorem schubert_last_product (a : B) (x : ∀ i, R i) :
    schubertWordProd (schubertLastMul hR a x) = schubertWordProd x * (a : G) := by
  unfold schubertWordProd
  rw [List.ofFn_succ', List.prod_concat, List.ofFn_succ', List.prod_concat]
  simp only [schubertLastMul, Fin.castSucc_ne_last, if_false, mul_one, if_true, mul_assoc]

noncomputable def schubertWordRight (hR : ∀ i, B ≤ R i) (a : B) :
    SchubertWord B R → SchubertWord B R :=
  Quotient.map (sa := schubertWordRel B R) (sb := schubertWordRel B R)
    (schubertLastMul hR a) (by
      rintro x y ⟨b, hb, h⟩
      refine ⟨b, hb, fun i => ?_⟩
      by_cases hi : i = Fin.last d
      · subst i
        simp [schubertLastMul, h, hb, mul_assoc]
      · simp [schubertLastMul, hi, h])

theorem schubert_word_right_one (z : SchubertWord B R) :
    schubertWordRight hR 1 z = z := by
  induction z using Quotient.inductionOn with
  | _ x =>
    change Quotient.mk (schubertWordRel B R) (schubertLastMul hR 1 x) = Quotient.mk _ x
    apply congrArg (Quotient.mk (schubertWordRel B R))
    funext i
    apply Subtype.ext
    simp [schubertLastMul]

theorem schubert_word_right_mul (a b : B) (z : SchubertWord B R) :
    schubertWordRight hR b (schubertWordRight hR a z) = schubertWordRight hR (a*b) z := by
  induction z using Quotient.inductionOn with
  | _ x =>
    change Quotient.mk (schubertWordRel B R) (schubertLastMul hR b (schubertLastMul hR a x)) =
      Quotient.mk _ (schubertLastMul hR (a*b) x)
    apply congrArg (Quotient.mk (schubertWordRel B R))
    funext i
    apply Subtype.ext
    by_cases hi : i = Fin.last d <;> simp [schubertLastMul, hi, mul_assoc]

theorem schubert_word_equivariant (hP : B ≤ P) (a : B) (z : SchubertWord B R) :
    schubertWordMap hP R (schubertWordRight hR a z) =
      schubertCosetRight P (a : G) (schubertWordMap hP R z) := by
  induction z using Quotient.inductionOn with
  | _ x =>
    exact congrArg (bigProjection P) (schubert_last_product hR a x)

theorem schubert_boundary_right (a : B) (z : SchubertWord B R) (i : Fin (d+1)) :
    schubertWordRight hR a z ∈ schubertBoundary B R i ↔ z ∈ schubertBoundary B R i := by
  induction z using Quotient.inductionOn with
  | _ x =>
    change (schubertLastMul hR a x i : G) ∈ B ↔ (x i : G) ∈ B
    by_cases hi : i = Fin.last d
    · simp only [schubertLastMul, if_pos hi, B.mul_mem_cancel_right a.property]
    · simp [schubertLastMul, hi]

end PositiveLength
end Manin
