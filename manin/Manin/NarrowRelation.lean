import Manin.IdealEuler

/-! §3. Narrow ray classes in integral coordinates. The generator of the
principal ratio I / J is a / b. Equal unit residues impose congruence to
one at the full modulus, and equal signs impose positivity at every real place. -/

namespace Manin

open scoped NumberField nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}

/-- Denominators are nonzero even at the unit modulus. -/
def NarrowRel (I J : PrimeToIdeal q) : Prop :=
  ∃ a b : 𝓞 K, a ≠ 0 ∧ b ≠ 0 ∧ IsUnit (Ideal.Quotient.mk q.val a) ∧
    Ideal.Quotient.mk q.val a = Ideal.Quotient.mk q.val b ∧
    (∀ σ : K →+* ℝ, (0 < σ a ↔ 0 < σ b)) ∧
    I.val * Ideal.span {b} = J.val * Ideal.span {a}

theorem narrowRel_refl (I : PrimeToIdeal q) : NarrowRel I I :=
  ⟨1, 1, one_ne_zero, one_ne_zero, by rw [map_one]; exact isUnit_one, rfl, fun _ => Iff.rfl, rfl⟩

omit [NumberField K] in
theorem narrowRel_symm {I J : PrimeToIdeal q} (h : NarrowRel I J) : NarrowRel J I := by
  obtain ⟨a, b, ha, hb, hu, he, hs, hi⟩ := h
  exact ⟨b, a, hb, ha, he ▸ hu, he.symm, fun σ => (hs σ).symm, hi.symm⟩

omit [NumberField K] in
private theorem realEmbed_mul (σ : K →+* ℝ) (a b : 𝓞 K) :
    σ (↑(a * b) : K) = σ a * σ b :=
  (congrArg σ (map_mul (algebraMap (𝓞 K) K) a b)).trans (map_mul σ _ _)

omit [NumberField K] in
private theorem sameSign_mul {a b c d : 𝓞 K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (σ : K →+* ℝ) (hab : 0 < σ a ↔ 0 < σ b) (hcd : 0 < σ c ↔ 0 < σ d) :
    0 < σ (↑(a * c) : K) ↔ 0 < σ (↑(b * d) : K) := by
  have hn (x : 𝓞 K) (hx : x ≠ 0) : σ x < 0 ↔ ¬ 0 < σ x := by
    have h : σ x ≠ 0 := (map_ne_zero σ).mpr (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hx)
    rw [not_lt, lt_iff_le_and_ne, and_iff_left h]
  rw [realEmbed_mul, realEmbed_mul,
    mul_pos_iff, mul_pos_iff, hn a ha, hn b hb, hn c hc, hn d hd, hab, hcd]

/-- Both witnesses can be taken totally positive and congruent to one.
If t lifts the inverse residue of a, scale both by a t², so the first
becomes a nonzero square. A zero lift is replaced by one at the unit modulus. -/
theorem narrowRel_iff_normalized {I J : PrimeToIdeal q} :
    NarrowRel I J ↔ ∃ a b : 𝓞 K, a ≠ 0 ∧ b ≠ 0 ∧
      Ideal.Quotient.mk q.val a = 1 ∧ Ideal.Quotient.mk q.val b = 1 ∧
      (∀ σ : K →+* ℝ, 0 < σ a ∧ 0 < σ b) ∧
      I.val * Ideal.span {b} = J.val * Ideal.span {a} := by
  constructor
  · rintro ⟨a, b, ha, hb, hu, he, hs, hi⟩
    let f := Ideal.Quotient.mk q.val
    obtain ⟨t, ht, hinv⟩ : ∃ t : 𝓞 K, t ≠ 0 ∧ f a * f t = 1 := by
      obtain ⟨u, hu⟩ := hu
      obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (↑(u⁻¹) : 𝓞 K ⧸ q.val)
      have hinv : f a * f t = 1 := by
        unfold f
        rw [← hu, ht, Units.mul_inv]
      by_cases hz : t = 0
      · rw [hz, map_zero, mul_zero] at hinv
        exact ⟨1, one_ne_zero, by rw [map_one, ← hinv, mul_zero]⟩
      exact ⟨t, hz, hinv⟩
    let c := a * (t * t)
    have hc : c ≠ 0 := mul_ne_zero ha (mul_ne_zero ht ht)
    have hac : a * c = (a * t) * (a * t) := by
      unfold c
      rw [← mul_assoc, mul_mul_mul_comm]
    have hone : f (a * c) = 1 := by rw [hac, map_mul, map_mul, hinv, one_mul]
    refine ⟨a * c, b * c, mul_ne_zero ha hc, mul_ne_zero hb hc, hone, ?_, ?_, ?_⟩
    · unfold f at hone
      rw [map_mul, ← he, ← map_mul]
      exact hone
    · intro σ
      have hpos : 0 < σ (↑(a * c) : K) := by
        rw [hac, realEmbed_mul]
        exact mul_self_pos.mpr ((map_ne_zero σ).mpr
          (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (mul_ne_zero ha ht)))
      exact ⟨hpos, (sameSign_mul ha hb hc hc σ (hs σ) Iff.rfl).mp hpos⟩
    · rw [← Ideal.span_singleton_mul_span_singleton b c, ← Ideal.span_singleton_mul_span_singleton a c,
        ← mul_assoc, hi, mul_assoc]
  · rintro ⟨a, b, ha, hb, hu, hv, hs, hi⟩
    exact ⟨a, b, ha, hb, by rw [hu]; exact isUnit_one, hu.trans hv.symm,
      fun σ => iff_of_true (hs σ).1 (hs σ).2, hi⟩

omit [NumberField K] in
theorem narrowRel_trans {I J L : PrimeToIdeal q} (h : NarrowRel I J) (k : NarrowRel J L) :
    NarrowRel I L := by
  obtain ⟨a, b, ha, hb, hu, he, hs, hi⟩ := h
  obtain ⟨c, d, hc, hd, hv, hf, ht, hj⟩ := k
  refine ⟨a * c, b * d, mul_ne_zero ha hc, mul_ne_zero hb hd, ?_, ?_,
    fun σ => sameSign_mul ha hb hc hd σ (hs σ) (ht σ), ?_⟩
  · rw [map_mul]
    exact hu.mul hv
  · rw [map_mul, map_mul, he, hf]
  · rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
      ← mul_assoc, hi, mul_right_comm, hj, mul_right_comm, mul_assoc]

/-- Integral ideal product, retaining the coprimality proof. -/
noncomputable def narrowMul (I J : PrimeToIdeal q) : PrimeToIdeal q :=
  ⟨I.val * J.val, mul_ne_zero I.property.1 J.property.1, I.property.2.mul_left J.property.2⟩

omit [NumberField K] in
theorem narrowRel_mul {I J L M : PrimeToIdeal q} (h : NarrowRel I J) (k : NarrowRel L M) :
    NarrowRel (narrowMul I L) (narrowMul J M) := by
  apply narrowRel_trans (J := narrowMul J L)
  · obtain ⟨a, b, ha, hb, hu, he, hs, hi⟩ := h
    refine ⟨a, b, ha, hb, hu, he, hs, ?_⟩
    dsimp only [narrowMul]
    rw [mul_right_comm, hi, mul_right_comm]
  · obtain ⟨a, b, ha, hb, hu, he, hs, hi⟩ := k
    refine ⟨a, b, ha, hb, hu, he, hs, ?_⟩
    dsimp only [narrowMul]
    rw [mul_assoc, hi, mul_assoc]

noncomputable def narrowSetoid (q : (Ideal (𝓞 K))⁰) : Setoid (PrimeToIdeal q) where
  r := NarrowRel
  iseqv := ⟨narrowRel_refl, narrowRel_symm, narrowRel_trans⟩

def NarrowClass (q : (Ideal (𝓞 K))⁰) := Quotient (narrowSetoid q)

noncomputable def narrowClass (I : PrimeToIdeal q) : NarrowClass q := Quotient.mk (narrowSetoid q) I

theorem narrowClass_eq_iff {I J : PrimeToIdeal q} :
    narrowClass I = narrowClass J ↔ NarrowRel I J :=
  ⟨Quotient.exact (s := narrowSetoid q), Quotient.sound (s := narrowSetoid q)⟩

theorem narrowClass_surjective (q : (Ideal (𝓞 K))⁰) :
    Function.Surjective (narrowClass (q := q)) :=
  fun C => Quotient.exists_rep (s := narrowSetoid q) C

noncomputable instance : One (NarrowClass q) :=
  ⟨narrowClass (q := q) ⟨1, one_ne_zero, isCoprime_one_left⟩⟩

noncomputable instance : Mul (NarrowClass q) :=
  ⟨fun C D => Quotient.liftOn₂ (s₁ := narrowSetoid q) (s₂ := narrowSetoid q) C D
    (fun I J => narrowClass (narrowMul I J))
    (fun _ _ _ _ h k => narrowClass_eq_iff.mpr (narrowRel_mul h k))⟩

noncomputable instance : CancelCommMonoid (NarrowClass q) where
  mul_assoc C D E := by
    obtain ⟨I, rfl⟩ := narrowClass_surjective q C
    obtain ⟨J, rfl⟩ := narrowClass_surjective q D
    obtain ⟨L, rfl⟩ := narrowClass_surjective q E
    exact congrArg narrowClass (show narrowMul (narrowMul I J) L = narrowMul I (narrowMul J L)
      from Subtype.ext (mul_assoc I.val J.val L.val))
  mul_comm C D := by
    obtain ⟨I, rfl⟩ := narrowClass_surjective q C
    obtain ⟨J, rfl⟩ := narrowClass_surjective q D
    exact congrArg narrowClass (show narrowMul I J = narrowMul J I
      from Subtype.ext (mul_comm I.val J.val))
  one_mul C := by
    obtain ⟨I, rfl⟩ := narrowClass_surjective q C
    change narrowClass (narrowMul ⟨1, one_ne_zero, isCoprime_one_left⟩ I) = narrowClass I
    exact congrArg narrowClass (Subtype.ext (one_mul I.val))
  mul_one C := by
    obtain ⟨I, rfl⟩ := narrowClass_surjective q C
    change narrowClass (narrowMul I ⟨1, one_ne_zero, isCoprime_one_left⟩) = narrowClass I
    exact congrArg narrowClass (Subtype.ext (mul_one I.val))
  mul_left_cancel C D E h := by
    obtain ⟨I, rfl⟩ := narrowClass_surjective q C
    obtain ⟨J, rfl⟩ := narrowClass_surjective q D
    obtain ⟨L, rfl⟩ := narrowClass_surjective q E
    change narrowClass (narrowMul I J) = narrowClass (narrowMul I L) at h
    obtain ⟨a, b, ha, hb, hu, he, hs, hi⟩ := narrowClass_eq_iff.mp h
    refine narrowClass_eq_iff.mpr ⟨a, b, ha, hb, hu, he, hs, ?_⟩
    dsimp only [narrowMul] at hi
    rw [mul_assoc, mul_assoc] at hi
    exact mul_left_cancel₀ I.property.1 hi

theorem narrowClass_multiplicative :
    IdealMultiplicative (narrowClass (q := q)) := by
  constructor
  · intro I hI
    change narrowClass I = narrowClass (q := q) ⟨1, one_ne_zero, isCoprime_one_left⟩
    exact congrArg narrowClass (Subtype.ext hI)
  · intro I J L hL
    change narrowClass L = narrowClass (narrowMul I J)
    exact congrArg narrowClass (Subtype.ext hL)

end Manin
