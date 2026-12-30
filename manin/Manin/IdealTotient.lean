import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.GroupTheory.Index
import Mathlib.Data.Real.Basic

/-! The Euler factor attached to the modulus of a narrow ray class group.
The reduction to prime powers includes the empty product for the unit ideal. -/

open scoped nonZeroDivisors Classical
open NumberField UniqueFactorizationMonoid

namespace Manin

/-- If a quotient detects exactly the nonunits as its kernel, its
cardinality determines the proportion of units. -/
theorem card_units_ratio_of_kernel {A B : Type*} [CommRing A] [CommRing B]
    [Finite A] (f : A →+* B) (hf : Function.Surjective f)
    (h : ∀ x, IsUnit x ↔ f x ≠ 0) :
    (Nat.card Aˣ : ℝ) / Nat.card A = 1 - (Nat.card B : ℝ)⁻¹ := by
  let S := f.toAddMonoidHom.ker
  letI := Fintype.ofFinite A
  letI : Finite B := Finite.of_surjective f hf
  have hA : (Nat.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hB : (Nat.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hk : Nat.card S * Nat.card B = Nat.card A := by
    rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective
      f.toAddMonoidHom hf).toEquiv]
    exact S.card_mul_index
  have hkr : (Nat.card S : ℝ) * Nat.card B = Nat.card A := by exact_mod_cast hk
  let e : Aˣ ≃ {x : A // x ∉ S} :=
    Equiv.ofBijective (fun u => ⟨u.val, (h u.val).mp u.isUnit⟩) (by
      refine ⟨fun u v huv => Units.ext (congrArg Subtype.val huv), ?_⟩
      intro x
      obtain ⟨u, hu⟩ := (h x.val).mpr x.property
      exact ⟨u, Subtype.ext hu⟩)
  have hu : Nat.card Aˣ = Nat.card A - Nat.card S := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    simp only [Nat.card_eq_fintype_card]
  have hle : Nat.card S ≤ Nat.card A :=
    Nat.card_le_card_of_injective (fun x : S => x.val) Subtype.val_injective
  rw [hu, Nat.cast_sub hle, sub_div, div_self hA, sub_right_inj, div_eq_iff hA,
    ← hkr, mul_comm (Nat.card B : ℝ)⁻¹, mul_assoc, mul_inv_cancel₀ hB, mul_one]

/-- Reduction modulo the prime detects units modulo every positive power. -/
theorem isUnit_of_prime_power_iff {A : Type*} [CommRing A] (p : Ideal A)
    [p.IsMaximal] {n : ℕ} (hn : n ≠ 0) (x : A ⧸ p ^ n) :
    IsUnit x ↔ Ideal.Quotient.factor (Ideal.pow_le_self (I := p) hn) x ≠ 0 := by
  letI := Ideal.Quotient.field p
  let f := Ideal.Quotient.factor (Ideal.pow_le_self (I := p) hn)
  refine ⟨fun hx => (hx.map f).ne_zero, fun hx => ?_⟩
  obtain ⟨y, hy⟩ := Ideal.Quotient.factor_surjective (Ideal.pow_le_self (I := p) hn) (f x)⁻¹
  have hk : f (x * y - 1) = 0 := by
    change f y = (f x)⁻¹ at hy
    rw [map_sub, map_mul, map_one, hy, mul_inv_cancel₀ hx, sub_self]
  have hnil : IsNilpotent (x * y - 1) := by
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (x * y - 1)
    rw [← hz] at hk ⊢
    have hzp : z ∈ p := Ideal.Quotient.eq_zero_iff_mem.mp hk
    exact ⟨n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.pow_mem_pow hzp n⟩
  exact isUnit_of_mul_isUnit_left (y := y) (by simpa using hnil.isUnit_add_one)

variable {K : Type*} [Field K] [NumberField K]

theorem ideal_totient_ratio_prime_power {p : Ideal (𝓞 K)} (hp : Prime p)
    {n : ℕ} (hn : n ≠ 0) :
    (Nat.card ((𝓞 K ⧸ p ^ n)ˣ) : ℝ) / (Ideal.absNorm (p ^ n) : ℝ) =
      1 - (Ideal.absNorm p : ℝ)⁻¹ := by
  letI : p.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  letI := Ideal.finiteQuotientOfFreeOfNeBot (p ^ n) (pow_ne_zero n hp.ne_zero)
  have h := card_units_ratio_of_kernel (A := 𝓞 K ⧸ p ^ n) (B := 𝓞 K ⧸ p)
    (Ideal.Quotient.factor (Ideal.pow_le_self hn)) (Ideal.Quotient.factor_surjective _)
    (isUnit_of_prime_power_iff p hn)
  exact h

/-- Repeated prime factors occur once in the product. -/
theorem mem_ideal_prime_factors (q : (Ideal (𝓞 K))⁰) (p : Ideal (𝓞 K)) :
    p ∈ (factors q.val).toFinset ↔ Prime p ∧ p ∣ q.val := by
  rw [Multiset.mem_toFinset, factors_eq_normalizedFactors,
    mem_normalizedFactors_iff (mem_nonZeroDivisors_iff_ne_zero.mp q.property)]

/-- The proportion of invertible residues is the product of inverse local
zeta factors at the primes dividing the modulus. -/
theorem ideal_totient_ratio (q : (Ideal (𝓞 K))⁰) :
    (Nat.card ((𝓞 K ⧸ q.val)ˣ) : ℝ) / (Ideal.absNorm q.val : ℝ) =
      ∏ p ∈ (factors q.val).toFinset, (1 - (Ideal.absNorm p : ℝ)⁻¹) := by
  have hq : q.val ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp q.property
  let e := IsDedekindDomain.quotientEquivPiFactors hq
  let eu := (Units.mapEquiv e.toMulEquiv).trans MulEquiv.piUnits
  change (Nat.card ((𝓞 K ⧸ q.val)ˣ) : ℝ) / (Nat.card (𝓞 K ⧸ q.val) : ℝ) = _
  rw [Nat.card_congr eu.toEquiv, Nat.card_congr e.toEquiv, Nat.card_pi, Nat.card_pi,
    Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib,
    ← (factors q.val).toFinset.prod_coe_sort (fun p => 1 - (Ideal.absNorm p : ℝ)⁻¹)]
  refine Finset.prod_congr rfl fun p _ => ?_
  have hp := Multiset.mem_toFinset.mp p.property
  exact ideal_totient_ratio_prime_power (prime_of_factor _ hp) (Multiset.count_pos.mpr hp).ne'

end Manin
