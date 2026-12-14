import QuadraticTwists.UnitGeneration
import QuadraticTwists.ConductorShape
import QuadraticTwists.MixedTrace
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.IntegralDomain

/-! # Uniqueness of the quadratic character of given conductor and parity -/
namespace QuadraticTwists.Arithmetic
open DirichletCharacter

namespace CharacterUnique

variable {q d p : ℕ} [NeZero q]

theorem reduced_one (hd : d ∣ q) (u : (ZMod q)ˣ) (hu : ZMod.unitsMap hd u = 1) :
    (d:ℤ) ∣ (u.val.val:ℤ) - 1 := by
  rw [← Units.eq_iff, Units.val_one, ZMod.unitsMap_def, Units.coe_map] at hu
  have hv : ZMod.castHom hd (ZMod d) u.val = ((u.val.val : ℤ) : ZMod d) := by simp
  rwa [MonoidHom.coe_coe, hv, ← Int.cast_one, eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub] at hu

/-- When p occurs exactly once in q, the kernel of reduction to q/p
embeds into the cyclic unit group modulo p. -/
theorem odd_cyclic (hp : p.Prime) (hd : p ∣ q) (hsq : ¬ p^2 ∣ q) :
    IsCyclic (ZMod.unitsMap (Nat.div_dvd_of_dvd hd)).ker := by
  have hcop : p.Coprime (q/p) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro he
    apply hsq
    rw [sq]
    exact (Nat.mul_dvd_mul_left p he).trans (dvd_of_eq (Nat.mul_div_cancel' hd))
  letI : Fact p.Prime := ⟨hp⟩
  let H := (ZMod.unitsMap (Nat.div_dvd_of_dvd hd)).ker
  apply isCyclic_of_injective ((ZMod.unitsMap hd).comp H.subtype)
  apply (injective_iff_map_eq_one _).mpr
  intro u hu
  have h₁ := reduced_one hd u.val hu
  have h₂ := reduced_one (Nat.div_dvd_of_dvd hd) u.val u.property
  have h := hcop.isCoprime.mul_dvd h₁ h₂
  rw [← Nat.cast_mul,Nat.mul_div_cancel' hd] at h
  apply Subtype.ext
  apply Units.ext
  have hh := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr h
  simpa using hh.symm

/-- The kernel at 2 contains at most one nonidentity element. -/
theorem two_cyclic (hd : 2 ∣ q) :
    IsCyclic (ZMod.unitsMap (Nat.div_dvd_of_dvd hd)).ker := by
  let H := (ZMod.unitsMap (Nat.div_dvd_of_dvd hd)).ker
  have he : (2:ZMod q) * ((q/2:ℕ) : ZMod q) = 0 := by
    simpa using congrArg (fun t : ℕ => (t:ZMod q)) (Nat.mul_div_cancel' hd)
  have ha (u : H) (hu : u ≠ 1) : (u.val : ZMod q) = 1 + ((q/2:ℕ):ZMod q) := by
    obtain ⟨k,hk⟩ := reduced_one (Nat.div_dvd_of_dvd hd) u.val u.property
    have hx : (u.val:ZMod q) - 1 = ((q/2:ℕ):ZMod q)*k := by
      simpa only [Int.cast_sub,Int.cast_natCast,Int.cast_one,Int.cast_mul,ZMod.natCast_zmod_val] using
        congrArg (fun t : ℤ => (t:ZMod q)) hk
    rcases Int.even_or_odd k with ⟨t,ht⟩|⟨t,ht⟩
    · exfalso
      apply hu
      apply Subtype.ext
      apply Units.ext
      change (u.val:ZMod q) = 1
      rw [ht,Int.cast_add] at hx
      linear_combination hx + (t:ZMod q)*he
    · rw [ht,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one] at hx
      linear_combination hx + (t:ZMod q)*he
  rcases subsingleton_or_nontrivial H with hh|hh
  · exact isCyclic_of_subsingleton
  obtain ⟨u,hu⟩ := exists_ne (1 : H)
  refine ⟨u,?_⟩
  intro x
  by_cases hx : x = 1
  · rw [hx]
    exact ⟨0, pow_zero u⟩
  have hxu : x = u := Subtype.ext (Units.ext ((ha x hx).trans (ha u hu).symm))
  rw [hxu]
  exact Subgroup.mem_zpowers _

/-- Every primitive quadratic character takes the value −1 on a
generator of a nontrivial reduction kernel at a proper divisor. -/
theorem generator_value (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hs : χ^2 = 1) (hd : d ∣ q) (hlt : d < q) (u : (ZMod.unitsMap hd).ker)
    (hg : ∀ x, x ∈ Submonoid.powers u) : χ u.val = -1 := by
  have hsq : (χ u.val)^2 = 1 := by
    rw [← MulChar.pow_apply_coe,hs,MulChar.one_apply_coe]
  refine (sq_eq_one_iff.mp hsq).resolve_left ?_
  intro hu
  have hf : χ.FactorsThrough d := by
    apply (factorsThrough_iff_ker_unitsMap hd).mpr
    intro x hx
    have he : χ.toUnitHom u.val = 1 := Units.ext hu
    obtain ⟨n,hn⟩ := (Submonoid.mem_powers_iff _ _).mp (hg ⟨x,hx⟩)
    have hx' : u.val^n = x := congrArg Subtype.val hn
    rw [MonoidHom.mem_ker, ← hx',map_pow,he,one_pow]
  have hle : χ.conductor ≤ d := Nat.sInf_le (show d ∈ χ.conductorSet from hf)
  rw [(isPrimitive_def χ).mp hχ] at hle
  exact not_le_of_gt hlt hle

theorem kernel_agreement (χ ψ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) (hs : χ^2 = 1) (ht : ψ^2 = 1)
    (hp : p.Prime) (hd : p ∣ q) (hsq : p ≠ 2 → ¬p^2 ∣ q) :
    (ZMod.unitsMap (Nat.div_dvd_of_dvd hd)).ker ≤ χ.toUnitHom.eqLocus ψ.toUnitHom := by
  let H := (ZMod.unitsMap (Nat.div_dvd_of_dvd hd)).ker
  have hcyc : IsCyclic H := by
    by_cases he : p = 2
    · subst p
      exact two_cyclic hd
    exact odd_cyclic hp hd (hsq he)
  obtain ⟨u,hg⟩ := IsCyclic.exists_monoid_generator (α := H)
  have hlt : q/p < q := Nat.div_lt_self (NeZero.pos _) hp.one_lt
  have hv : χ.toUnitHom u.val = ψ.toUnitHom u.val := by
    apply Units.ext
    rw [MulChar.coe_toUnitHom, MulChar.coe_toUnitHom]
    exact (generator_value χ hχ hs _ hlt u hg).trans (generator_value ψ hψ ht _ hlt u hg).symm
  intro x hx
  obtain ⟨n,hn⟩ := (Submonoid.mem_powers_iff _ _).mp (hg ⟨x,hx⟩)
  have hx' : u.val^n = x := congrArg Subtype.val hn
  change χ.toUnitHom x = ψ.toUnitHom x
  rw [← hx',map_pow,map_pow,hv]

end CharacterUnique

/-- A primitive real Dirichlet character is determined by its conductor
and its value on −1. The proof includes the trivial character at q = 1. -/
theorem classification : MixedTrace.Classification := by
  rintro ⟨q,hq,χ,hχ,hs⟩ ⟨r,hr,ψ,hψ,ht⟩ (he : q = r) hp
  subst r
  letI : NeZero q := ⟨hq.ne'⟩
  let D : Twist := ⟨q,hq,χ,hχ,hs⟩
  have hsq (p : ℕ) (hh : Nat.Prime p) : p ≠ 2 → ¬ p^2 ∣ q := Scaled.no_odd_square D hh
  let H := χ.toUnitHom.eqLocus ψ.toUnitHom
  have hm : -1 ∈ H := by
    change χ.toUnitHom (-1) = ψ.toUnitHom (-1)
    apply Units.ext
    exact hp
  have htop := Scaled.unit_generation (q := q) (Scaled.no_sixteen D) hsq H hm
    (fun p hh hd => CharacterUnique.kernel_agreement χ ψ hχ hψ hs ht hh hd (hsq p hh))
  funext n
  change χ (n:ZMod q) = ψ (n:ZMod q)
  by_cases hu : IsUnit (n:ZMod q)
  · have hmem : hu.unit ∈ H := by rw [htop]; exact Subgroup.mem_top _
    change χ.toUnitHom hu.unit = ψ.toUnitHom hu.unit at hmem
    exact congrArg Units.val hmem
  · rw [χ.map_nonunit hu,ψ.map_nonunit hu]

end QuadraticTwists.Arithmetic
