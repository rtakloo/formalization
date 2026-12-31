import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-! Lemma 6.2. A choice of residue representatives gives two digits
modulo the square of a principal prime. -/
namespace Manin

variable {O k : Type*} [CommRing O] [IsDomain O] [CommRing k]
    {π : O} {e : O →+* k}

theorem local_square_bijective (hπ : π ≠ 0) (hk : RingHom.ker e = Ideal.span {π})
    (s : k → O) (hs : ∀ a, e (s a) = a) :
    Function.Bijective (fun a : k × k =>
      Ideal.Quotient.mk (Ideal.span {π ^ 2}) (s a.1 + π * s a.2)) := by
  have h0 : e π = 0 := by
    rw [← RingHom.mem_ker, hk, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ h
    change Ideal.Quotient.mk _ (s a + π * s b) = Ideal.Quotient.mk _ (s c + π * s d) at h
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, pow_two] at h
    obtain ⟨t,ht⟩ := h
    have hac : a = c := by
      simpa only [map_sub, map_add, map_mul, hs, h0, zero_mul, add_zero, sub_eq_zero]
        using congrArg e ht
    subst c
    rw [add_sub_add_left_eq_sub, ← mul_sub, mul_assoc] at ht
    have hbd : b = d := by
      simpa only [map_sub, hs, map_mul, h0, zero_mul, sub_eq_zero]
        using congrArg e (mul_left_cancel₀ hπ ht)
    exact Prod.ext rfl hbd
  · intro q
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective q
    have hd (z : O) : π ∣ z - s (e z) := by
      rw [← Ideal.mem_span_singleton, ← hk, RingHom.mem_ker, map_sub, hs, sub_self]
    obtain ⟨y,hy⟩ := hd x
    obtain ⟨z,hz⟩ := hd y
    refine ⟨(e x, e y), ?_⟩
    symm
    change Ideal.Quotient.mk _ x = Ideal.Quotient.mk _ (s (e x) + π * s (e y))
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨z, by rw [sub_add_eq_sub_sub, hy, ← mul_sub, hz, ← mul_assoc, pow_two]⟩

noncomputable def localSquareEquiv (hπ : π ≠ 0) (he : Function.Surjective e)
    (hk : RingHom.ker e = Ideal.span {π}) : (k × k) ≃ (O ⧸ Ideal.span {π ^ 2}) :=
  Equiv.ofBijective _ (local_square_bijective hπ hk (Function.surjInv he)
    (Function.rightInverse_surjInv he))

theorem local_square_finite [Finite k] (hπ : π ≠ 0) (he : Function.Surjective e)
    (hk : RingHom.ker e = Ideal.span {π}) : Finite (O ⧸ Ideal.span {π ^ 2}) :=
  Finite.of_equiv _ (localSquareEquiv hπ he hk)

theorem local_square_card (hπ : π ≠ 0) (he : Function.Surjective e)
    (hk : RingHom.ker e = Ideal.span {π}) :
    Nat.card (O ⧸ Ideal.span {π ^ 2}) = Nat.card k ^ 2 := by
  rw [← Nat.card_congr (localSquareEquiv hπ he hk), Nat.card_prod, pow_two]

end Manin
