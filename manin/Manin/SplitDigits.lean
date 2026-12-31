import Mathlib.NumberTheory.NumberField.FinitePlaces
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Data.ZMod.Basic

/-! §6. At a place with the rational p-adic norm and residue cardinality
p, every integral residue modulo any prime power has an integer lift. -/

namespace Manin

open IsDedekindDomain
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    {v : HeightOneSpectrum (𝓞 K)} (hv : Ideal.absNorm v.asIdeal = p)
    (hn : ∀ a : ℕ, ‖(a : v.adicCompletion K)‖ = ‖(a : ℚ_[p])‖)
    (hb : ∀ x : 𝓞 K, ∀ n : ℕ, x ∈ v.asIdeal ^ n →
      ‖NumberField.FinitePlace.embedding v (x : K)‖ ≤ (p : ℝ) ^ (-(n : ℤ)))

include hv hn hb

theorem split_natCast_mem_pow_iff (a n : ℕ) :
    (a : 𝓞 K) ∈ v.asIdeal ^ n ↔ p ^ n ∣ a := by
  constructor
  · intro ha
    have h := hb a n ha
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap, map_natCast] at h
    have he : NumberField.FinitePlace.embedding v (a : K) = (a : v.adicCompletion K) :=
      map_natCast (NumberField.FinitePlace.embedding v) a
    rw [he, hn] at h
    rw [← Int.natCast_dvd_natCast, Nat.cast_pow, ← padicNormE.norm_int_le_pow_iff_dvd]
    simpa only [Int.cast_natCast] using h
  · rintro ⟨b,rfl⟩
    have hm := Ideal.absNorm_mem (v.asIdeal ^ n)
    rw [map_pow, hv] at hm
    rw [Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ hm

theorem split_quotient_charP (n : ℕ) : CharP (𝓞 K ⧸ v.asIdeal ^ n) (p ^ n) := by
  refine ⟨fun a => ?_⟩
  rw [← split_natCast_mem_pow_iff hv hn hb, ← Ideal.Quotient.eq_zero_iff_mem,
    map_natCast]

theorem split_quotient_equiv (n : ℕ) :
    Nonempty (ZMod (p ^ n) ≃+* (𝓞 K ⧸ v.asIdeal ^ n)) := by
  classical
  have hc : Ideal.absNorm (v.asIdeal ^ n) = p ^ n := by rw [map_pow,hv]
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hc
  haveI : Finite (𝓞 K ⧸ v.asIdeal ^ n) :=
    Nat.finite_of_card_ne_zero (hc.trans_ne (pow_ne_zero n (Fact.out : p.Prime).ne_zero))
  letI := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal ^ n)
  rw [Nat.card_eq_fintype_card] at hc
  haveI := split_quotient_charP hv hn hb n
  exact ⟨ZMod.ringEquiv _ hc⟩

theorem exists_int_sub_mem_split_pow (x : 𝓞 K) (n : ℕ) :
    ∃ a : ℤ, x - (a : 𝓞 K) ∈ v.asIdeal ^ n := by
  obtain ⟨e⟩ := split_quotient_equiv hv hn hb n
  obtain ⟨b,he⟩ := e.surjective (Ideal.Quotient.mk (v.asIdeal ^ n) x)
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective b
  refine ⟨a, Ideal.Quotient.eq.mp ?_⟩
  exact he.symm.trans ((map_intCast e a).trans (map_intCast (Ideal.Quotient.mk (v.asIdeal ^ n)) a).symm)

end Manin
