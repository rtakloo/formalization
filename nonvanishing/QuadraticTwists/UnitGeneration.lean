import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Factors
import Mathlib.Algebra.Group.Subgroup.Ker

/-! # Generation of units by the last local kernels and the global sign

If a subgroup contains the reduction kernels for levels a and b,
it contains the one for their greatest common divisor. For a quadratic
conductor the common divisor of all levels q/p divides four.
-/
namespace QuadraticTwists.Scaled

variable {q : ℕ} [NeZero q]

/-- Glue residues mod a and b, then lift the resulting unit from the
least common multiple to q. -/
theorem kernel_gcd {a b : ℕ} (ha : a ∣ q) (hb : b ∣ q)
    (H : Subgroup (ZMod q)ˣ) (hA : (ZMod.unitsMap ha).ker ≤ H)
    (hB : (ZMod.unitsMap hb).ker ≤ H) :
    (ZMod.unitsMap ((Nat.gcd_dvd_left a b).trans ha)).ker ≤ H := by
  intro u hu
  let x := (u : ZMod q).val
  have hx : (x : ZMod q) = u := ZMod.natCast_zmod_val _
  have he : x ≡ 1 [MOD Nat.gcd a b] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have hu' := congrArg Units.val (MonoidHom.mem_ker.mp hu)
    rw [ZMod.unitsMap_val,← hx,ZMod.cast_natCast ((Nat.gcd_dvd_left a b).trans ha)] at hu'
    simpa only [Units.val_one,Nat.cast_one] using hu'
  obtain ⟨z,hza,hzb⟩ := Nat.chineseRemainder' he
  have hza' : (z : ZMod a) = ZMod.unitsMap ha u := by
    rw [ZMod.unitsMap_val,← hx,ZMod.cast_natCast ha]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hza
  have hzb' : (z : ZMod b) = 1 := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hzb
  have ua : z.Coprime a := (ZMod.isUnit_iff_coprime _ _).mp (hza'.symm ▸ (ZMod.unitsMap ha u).isUnit)
  have ub : z.Coprime b := (ZMod.isUnit_iff_coprime _ _).mp (hzb'.symm ▸ isUnit_one)
  have uz : z.Coprime (Nat.lcm a b) :=
    Nat.Coprime.of_dvd_right (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
      (ua.mul_right ub)
  obtain ⟨v,hv⟩ := ZMod.unitsMap_surjective (Nat.lcm_dvd ha hb) (ZMod.unitOfCoprime z uz)
  have heq {d : ℕ} (hd : d ∣ Nat.lcm a b) : (ZMod.unitsMap (hd.trans (Nat.lcm_dvd ha hb)) v :
      ZMod d) = z := by
    rw [← ZMod.unitsMap_comp hd (Nat.lcm_dvd ha hb),MonoidHom.comp_apply,hv,ZMod.unitsMap_val,
      ZMod.coe_unitOfCoprime,ZMod.cast_natCast hd]
  have hvb : v ∈ H := hB (MonoidHom.mem_ker.mpr (Units.ext
    ((heq (Nat.dvd_lcm_right a b)).trans hzb')))
  have hva : ZMod.unitsMap ha v = ZMod.unitsMap ha u :=
    Units.ext ((heq (Nat.dvd_lcm_left a b)).trans hza')
  have huv : u / v ∈ H := hA (MonoidHom.mem_ker.mpr (by rw [map_div,hva,div_self']))
  simpa only [div_mul_cancel] using H.mul_mem huv hvb

omit [NeZero q] in
theorem map_negative_one {d : ℕ} (hd : d ∣ q) : ZMod.unitsMap hd (-1) = -1 := by
  apply Units.ext
  rw [ZMod.unitsMap_val,Units.val_neg,Units.val_one,ZMod.cast_neg hd,ZMod.cast_one hd,
    Units.val_neg,Units.val_one]

/-- A unit modulo a divisor of four is a sign. -/
theorem unit_sign {d : ℕ} (hd : d ∣ 4) (u : (ZMod d)ˣ) : u = 1 ∨ u = -1 := by
  obtain ⟨v,rfl⟩ := ZMod.unitsMap_surjective hd u
  have hall : ∀ x y : ZMod 4, x*y = 1 → x = 1 ∨ x = -1 := by decide
  rcases hall v.val v.inv v.val_inv with h|h
  · left
    rw [show v = 1 from Units.ext h,map_one]
  · right
    rw [show v = -1 from Units.ext h,map_negative_one]

/-- For the conductor shape of primitive real characters, a subgroup
containing every final local kernel and the common sign is all units. -/
theorem unit_generation (h16 : ¬16 ∣ q)
    (hsq : ∀ p : ℕ, Nat.Prime p → p ≠ 2 → ¬ p^2 ∣ q) (H : Subgroup (ZMod q)ˣ)
    (hm : -1 ∈ H)
    (h : ∀ p : ℕ, Nat.Prime p → ∀ hd : p ∣ q, (ZMod.unitsMap (Nat.div_dvd_of_dvd hd)).ker ≤ H) :
    H = ⊤ := by
  classical
  have hex : ∃ d : ℕ, ∃ hd : d ∣ q, (ZMod.unitsMap hd).ker ≤ H := by
    refine ⟨q,dvd_refl _,?_⟩
    intro u hu
    rw [MonoidHom.mem_ker,ZMod.unitsMap_self,MonoidHom.id_apply] at hu
    exact hu.symm ▸ H.one_mem
  let d := Nat.find hex
  obtain ⟨hd,hker⟩ := Nat.find_spec hex
  have hdiv (p : ℕ) (hp : Nat.Prime p) (hpd : p ∣ d) : p*d ∣ q := by
    have hpq := hpd.trans hd
    have hmin : d ≤ Nat.gcd d (q/p) := Nat.find_min' hex
      ⟨(Nat.gcd_dvd_left d (q/p)).trans hd,kernel_gcd hd (Nat.div_dvd_of_dvd hpq)
        H hker (h p hp hpq)⟩
    have heq : Nat.gcd d (q/p) = d := le_antisymm
      (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd (NeZero.pos _)) (Nat.gcd_dvd_left _ _)) hmin
    exact (Nat.dvd_div_iff_mul_dvd hpq).mp (Nat.gcd_eq_left_iff_dvd.mp heq)
  have h4 : d ∣ 4 := by
    rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd d with ⟨k,hk⟩|⟨p,hp,hpd,ho⟩
    · have hsmall : k ≤ 2 := by
        by_contra! hh
        have he : 8 ∣ d := hk.symm ▸ pow_dvd_pow 2 (show 3 ≤ k from hh)
        exact h16 ((mul_dvd_mul_left 2 he).trans
          (hdiv 2 Nat.prime_two ((show 2 ∣ 8 by decide).trans he)))
      rw [hk]
      exact pow_dvd_pow 2 hsmall
    · have hp2 : p ≠ 2 := by rintro rfl; exact (by decide : ¬ Odd (2 : ℕ)) ho
      exact (hsq p hp hp2 (by rw [sq]; exact (mul_dvd_mul_left p hpd).trans (hdiv p hp hpd))).elim
  apply (Subgroup.eq_top_iff' _).mpr
  intro u
  rcases unit_sign h4 (ZMod.unitsMap hd u) with hu|hu
  · exact hker (MonoidHom.mem_ker.mpr hu)
  · have hneg : u / (-1) ∈ H := hker (MonoidHom.mem_ker.mpr (by
      rw [map_div,hu,map_negative_one,div_self']))
    simpa only [div_mul_cancel] using H.mul_mem hneg hm

end QuadraticTwists.Scaled
