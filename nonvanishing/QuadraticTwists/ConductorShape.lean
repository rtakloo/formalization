import QuadraticTwists.Primitive

/-! # The odd and dyadic exponents of a primitive quadratic conductor -/
namespace QuadraticTwists.Scaled
open Arithmetic DirichletCharacter

/-- A proper divisor d of the conductor cannot be twice a square-zero residue.
Otherwise every unit congruent to one modulo d is a square, so the character
factors through d. -/
theorem no_half_step (D : Twist) {d : ℕ} (hd : d ∣ D.q) (hlt : d < D.q)
    (e : ZMod D.q) (he : 2*e = d) (hs : e^2 = 0) : False := by
  letI : NeZero D.q := ⟨D.positive.ne'⟩
  have hf : D.χ.FactorsThrough d := by
    apply (factorsThrough_iff_ker_unitsMap hd).mpr
    intro u hu
    rw [MonoidHom.mem_ker, ← Units.eq_iff, Units.val_one, ZMod.unitsMap_def, Units.coe_map] at hu
    have hv : ZMod.castHom hd (ZMod d) u.val = ((u.val.val : ℤ) : ZMod d) := by simp
    rw [MonoidHom.coe_coe, hv, ← Int.cast_one, eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub] at hu
    obtain ⟨k,hk⟩ := hu
    have hx : u.val - 1 = (d:ZMod D.q)*k := by
      have hh := congrArg (fun t : ℤ => (t:ZMod D.q)) hk
      simpa using hh
    have hy : (1 + e*(k : ZMod D.q))^2 = u.val := by
      linear_combination (k:ZMod D.q)^2 * hs + (k:ZMod D.q)*he - hx
    have hu' : IsUnit (1 + e*(k : ZMod D.q)) :=
      (isUnit_pow_iff two_ne_zero).mp (hy.symm ▸ u.isUnit)
    rw [MonoidHom.mem_ker, ← Units.eq_iff, MulChar.coe_toUnitHom, Units.val_one,
      ← hy,map_pow,← MulChar.pow_apply' _ two_ne_zero,D.quadratic,MulChar.one_apply hu']
  have hle : D.χ.conductor ≤ d := Nat.sInf_le (show d ∈ D.χ.conductorSet from hf)
  rw [(isPrimitive_def D.χ).mp D.primitive] at hle
  exact not_le_of_gt hlt hle

/-- Every odd prime divides a primitive quadratic conductor at most once. -/
theorem no_odd_square (D : Twist) {p : ℕ} (hp : Nat.Prime p) (ho : p ≠ 2) :
    ¬ p^2 ∣ D.q := by
  rintro ⟨r,hr⟩
  have hq : D.q = p*(p*r) := by rw [hr,sq,mul_assoc]
  have hrp : 0 < p*r := Nat.pos_of_mul_pos_left (hq ▸ D.positive : 0 < p*(p*r))
  have hlt : p*r < D.q := by
    rw [hq]
    exact lt_mul_of_one_lt_left hrp hp.one_lt
  obtain ⟨m,hm⟩ := hp.odd_of_ne_two ho
  have hzero : (p:ZMod D.q)^2*r = 0 := by
    rw [← Nat.cast_pow,← Nat.cast_mul,← hr,ZMod.natCast_self]
  have hm' : (p:ZMod D.q) = 2*m+1 := by simp [hm]
  refine no_half_step D ⟨p,hq.trans (mul_comm _ _)⟩ hlt (((m:ZMod D.q)+1)*p*r) ?_ ?_
  · rw [Nat.cast_mul]
    linear_combination hzero - (p:ZMod D.q)*r*hm'
  · linear_combination ((m:ZMod D.q)+1)^2*r*hzero

/-- The dyadic part of a primitive quadratic conductor divides eight. -/
theorem no_sixteen (D : Twist) : ¬ 16 ∣ D.q := by
  rintro ⟨r,hr⟩
  have hzero : 16*(r:ZMod D.q) = 0 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      (show ((16*r:ℕ):ZMod D.q) = 0 by rw [← hr,ZMod.natCast_self])
  have hlt : 8*r < D.q := by have := D.positive; omega
  refine no_half_step D ⟨2,by omega⟩ hlt (4*r) ?_ ?_
  · push_cast
    ring
  · linear_combination (r:ZMod D.q)*hzero

end QuadraticTwists.Scaled
