import Manin.NarrowRelation
import Mathlib.NumberTheory.NumberField.ClassNumber

/-! Lemma 3.3. An inverse ordinary class representative prime to the modulus
lets us record each class by finite data, retaining all real signs. -/

namespace Manin

open scoped NumberField nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}

private noncomputable def ordinaryLabel (I : PrimeToIdeal q) : ClassGroup (𝓞 K) :=
  ClassGroup.mk0 ⟨I.val, mem_nonZeroDivisors_iff_ne_zero.mpr I.property.1⟩

/-- A power of a representative realizes the inverse ordinary class,
so the auxiliary ideal still avoids every prime of the modulus. -/
private theorem inverse_label (c : Set.range (ordinaryLabel (q := q))) :
    ∃ J : PrimeToIdeal q, ordinaryLabel J = c.val⁻¹ := by
  obtain ⟨I, hI⟩ := c.property
  let n := Fintype.card (ClassGroup (𝓞 K)) - 1
  let J : PrimeToIdeal q :=
    ⟨I.val ^ n, pow_ne_zero n I.property.1, I.property.2.pow_left⟩
  refine ⟨J, ?_⟩
  let A : (Ideal (𝓞 K))⁰ := ⟨I.val, mem_nonZeroDivisors_iff_ne_zero.mpr I.property.1⟩
  change ClassGroup.mk0 (A ^ n) = c.val⁻¹
  rw [map_pow, show ClassGroup.mk0 A = c.val from hI]
  apply eq_inv_of_mul_eq_one_left
  unfold n
  rw [← pow_succ, Nat.sub_add_cancel (Fintype.card_pos (α := ClassGroup (𝓞 K)))]
  exact pow_card_eq_one

/-- Multiplying by a fixed auxiliary ideal in the inverse ordinary class
gives a generator whose residue is a unit even for non-squarefree moduli. -/
private theorem narrow_generator (I J : PrimeToIdeal q)
    (h : ordinaryLabel J = (ordinaryLabel I)⁻¹) :
    ∃ a : 𝓞 K, a ≠ 0 ∧ IsUnit (Ideal.Quotient.mk q.val a) ∧
      J.val * I.val = Ideal.span {a} := by
  unfold ordinaryLabel at h
  obtain ⟨a, ha, he⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp h
  refine ⟨a, ha, ?_, he⟩
  have hc : IsCoprime (J.val * I.val) q.val := J.property.2.mul_left I.property.2
  change J.val * I.val = Ideal.span {a} at he
  rw [he] at hc
  obtain ⟨x, hx, y, hy, hxy⟩ := hc.exists
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hx
  apply isUnit_of_mul_eq_one _ (Ideal.Quotient.mk q.val b)
  rw [← map_mul, ← map_one (Ideal.Quotient.mk q.val)]
  apply Ideal.Quotient.eq.mpr
  rw [← hxy, sub_add_cancel_left]
  exact q.val.neg_mem hy

/-- Finiteness for every nonzero integral modulus, including the unit ideal.
Two representatives with matching ordinary classes, residues of the chosen
generators and real signs have the same narrow class. -/
theorem narrowClass_finite (q : (Ideal (𝓞 K))⁰) : Finite (NarrowClass q) := by
  classical
  letI := Ideal.finiteQuotientOfFreeOfNeBot q.val (nonZeroDivisors.ne_zero q.property)
  let c : PrimeToIdeal q → Set.range (ordinaryLabel (q := q)) :=
    fun I => ⟨ordinaryLabel I, I, rfl⟩
  choose J hJ using fun j : Set.range (ordinaryLabel (q := q)) => inverse_label j
  choose a ha hu he using fun I : PrimeToIdeal q => narrow_generator I (J (c I)) (hJ (c I))
  let s : PrimeToIdeal q → (K →+* ℝ) → Prop := fun I σ => 0 < σ (a I : K)
  let f := fun I : PrimeToIdeal q => (c I, Ideal.Quotient.mk q.val (a I), s I)
  have hf (I I' : PrimeToIdeal q) (h : f I = f I') : narrowClass I = narrowClass I' := by
    obtain ⟨hc, hr, hs⟩ := (show c I = c I' ∧
      Ideal.Quotient.mk q.val (a I) = Ideal.Quotient.mk q.val (a I') ∧ s I = s I' by
      simpa only [f, Prod.mk.injEq] using h)
    apply narrowClass_eq_iff.mpr
    refine ⟨a I, a I', ha I, ha I', hu I, hr, fun σ => iff_of_eq (congrFun hs σ), ?_⟩
    rw [← he I', ← he I, hc]
    ac_rfl
  choose r hr using narrowClass_surjective q
  refine Finite.of_injective (fun x => f (r x)) ?_
  intro x y h
  exact (hr x).symm.trans ((hf (r x) (r y) h).trans (hr y))

attribute [instance] narrowClass_finite

/-- Cancellation makes translation injective, hence surjective by finiteness. -/
noncomputable instance (q : (Ideal (𝓞 K))⁰) : CommGroup (NarrowClass q) := by
  have h (x : NarrowClass q) : ∃ y, y * x = 1 :=
    Finite.surjective_of_injective (f := fun y => y * x) (fun {_ _} h => mul_right_cancel h) 1
  exact { (inferInstance : CancelCommMonoid (NarrowClass q)) with
    inv := fun x => (h x).choose
    inv_mul_cancel := fun x => (h x).choose_spec }

end Manin
