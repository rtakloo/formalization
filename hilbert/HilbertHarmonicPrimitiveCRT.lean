import HilbertAdjointKronecker
import Mathlib.Data.Nat.GCD.BigOperators

/-! §22–30, lines 7022–7025. The global primitive character.
The kernel lift adapts the proof of QuadraticTwists.Arithmetic.MixedCharacter.gcd_factor
to isolate a single local factor by imposing the residue one at the other factors. -/

namespace QuadraticTwists.Hilbert.Hecke
open Finset DirichletCharacter
open scoped Classical

theorem harmonic_local_conductor_dvd {a k N : ℕ} [NeZero a]
    (hN : a * k = N) (hk : a.Coprime k)
    (X : DirichletCharacter ℂ a) (Y : DirichletCharacter ℂ N)
    (hX : X.IsPrimitive) (h : ∀ z : ℕ, z ≡ 1 [MOD k] → X z = Y z) :
    a ∣ Y.conductor := by
  let b := Y.conductor * k
  have hf : X.FactorsThrough (Nat.gcd a b) := by
    apply (factorsThrough_iff_ker_unitsMap (Nat.gcd_dvd_left a b)).mpr
    intro u hu
    rw [MonoidHom.mem_ker] at hu ⊢
    let x := (u : ZMod a).val
    have hx : (x : ZMod a) = u := ZMod.natCast_zmod_val _
    have he : x ≡ 1 [MOD Nat.gcd a b] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      have hd := congrArg Units.val hu
      rw [ZMod.unitsMap_val,← hx, ZMod.cast_natCast (Nat.gcd_dvd_left a b)] at hd
      simpa only [Units.val_one,Nat.cast_one] using hd
    obtain ⟨z,hza,hzb⟩ := Nat.chineseRemainder' he
    have ha := ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hza).trans hx
    have hzk := hzb.of_dvd (dvd_mul_left k Y.conductor)
    have hb : (z : ZMod k) = 1 := by
      simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hzk
    have hc : (z : ZMod Y.conductor) = 1 := by
      simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr
        (hzb.of_dvd (dvd_mul_right Y.conductor k))
    have ua : z.Coprime a := (ZMod.isUnit_iff_coprime _ _).mp (ha.symm ▸ u.isUnit)
    have uk : z.Coprime k := (ZMod.isUnit_iff_coprime _ _).mp (hb.symm ▸ isUnit_one)
    have uz : IsUnit (z : ZMod N) :=
      (ZMod.isUnit_iff_coprime _ _).mpr (hN ▸ ua.mul_right uk)
    apply Units.ext
    rw [MulChar.coe_toUnitHom,← ha,h z hzk,Units.val_one]
    obtain ⟨hd,χ,hχ⟩ := Y.factorsThrough_conductor
    rw [hχ, ← uz.unit_spec, changeLevel_eq_cast_of_dvd, uz.unit_spec,
      ZMod.cast_natCast hd, hc, map_one]
  have hl : X.conductor ≤ Nat.gcd a b := Nat.sInf_le (show _ ∈ X.conductorSet from hf)
  rw [X.isPrimitive_def.mp hX] at hl
  have hg := le_antisymm (Nat.le_of_dvd (NeZero.pos a) (Nat.gcd_dvd_left a b)) hl
  exact hk.dvd_of_dvd_mul_right (hg ▸ Nat.gcd_dvd_right a b : a ∣ b)

theorem harmonic_crt_product {N : ℕ} [NeZero N] (s : Finset ℕ) (m : ℕ → ℕ)
    (hm : ∏ p ∈ s, m p = N)
    (hcop : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → (m p).Coprime (m q))
    (f : ∀ p, DirichletCharacter ℂ (m p))
    (hp : ∀ p ∈ s, (f p).IsPrimitive) (hq : ∀ p ∈ s, (f p).IsQuadratic) :
    ∃ χ : DirichletCharacter ℂ N, χ.IsPrimitive ∧ χ.IsQuadratic ∧
      ∀ n : ℕ, χ n = ∏ p ∈ s, f p n := by
  let F (x : ZMod N) := ∏ p ∈ s, f p x.val
  have hF (n : ℕ) : F n = ∏ p ∈ s, f p n := by
    refine prod_congr rfl fun p h => congrArg (f p) ?_
    have hd : m p ∣ N := hm ▸ dvd_prod_of_mem m h
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      (((ZMod.natCast_eq_natCast_iff _ _ N).mp (ZMod.natCast_zmod_val (n : ZMod N))).of_dvd hd)
  let χ : DirichletCharacter ℂ N := {
    toFun := F
    map_one' := by simpa using hF 1
    map_mul' := by
      intro x y
      change F (x * y) = F x * F y
      rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, ← Nat.cast_mul, hF, hF, hF]
      simp only [Nat.cast_mul, map_mul, prod_mul_distrib]
    map_nonunit' := by
      intro x hx
      have he : ¬ x.val.Coprime (∏ p ∈ s, m p) := by
        rw [hm, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
        exact hx
      rw [Nat.coprime_prod_right_iff] at he
      simp only [not_forall, Classical.not_imp] at he
      obtain ⟨p,h,hbad⟩ := he
      exact prod_eq_zero h (MulChar.map_nonunit (f p)
        (fun hu => hbad ((ZMod.isUnit_iff_coprime _ _).mp hu))) }
  have hv (n : ℕ) : χ n = ∏ p ∈ s, f p n := hF n
  refine ⟨χ, ?_, ?_, hv⟩
  · apply χ.isPrimitive_def.mpr
    refine Nat.dvd_antisymm χ.conductor_dvd_level ?_
    have hd (p : ℕ) (h : p ∈ s) : m p ∣ χ.conductor := by
      have hN := (mul_prod_erase s m h).trans hm
      letI : NeZero (m p) := ⟨left_ne_zero_of_mul (hN.trans_ne (NeZero.ne N))⟩
      apply harmonic_local_conductor_dvd hN _ (f p) χ (hp p h)
      · intro z hz
        rw [hv, prod_eq_single_of_mem p h]
        intro q hq' hne
        have hqz := hz.of_dvd (dvd_prod_of_mem m (mem_erase.mpr ⟨hne,hq'⟩))
        rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hqz, Nat.cast_one, map_one]
      · exact Nat.Coprime.prod_right fun q hq' =>
          hcop p h q (mem_erase.mp hq').2 (mem_erase.mp hq').1.symm
    suffices ∀ t ⊆ s, (∏ p ∈ t, m p) ∣ χ.conductor by
      simpa only [hm] using this s (Subset.rfl)
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert p t h ih =>
      intro ht
      rw [prod_insert h]
      obtain ⟨h1,h2⟩ := insert_subset_iff.mp ht
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd
        (Nat.Coprime.prod_right fun q hq' => hcop p h1 q (h2 hq') (by rintro rfl; contradiction))
        (hd p h1) (ih h2)
  · intro x
    let P (a : ℂ) := a = 0 ∨ a = 1 ∨ a = -1
    change P (∏ p ∈ s, f p x.val)
    refine prod_induction _ P ?_ (.inr (.inl rfl)) (fun p h => hq p h _)
    intro a b ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> simp [P]

/-- Includes the empty product at D = 1. Agreement holds at all positive integers,
including those with a prime factor in common with the discriminant. -/
theorem harmonic_primitive_kronecker {D : ℤ} (hD : rationalFundamental D) :
    ∃ χ : DirichletCharacter ℂ D.natAbs, χ.IsPrimitive ∧ χ.IsQuadratic ∧
      (∀ n : ℕ, 0 < n → χ n = (rationalKronecker D n : ℂ)) ∧
      ∀ n : ℕ, 0 < n → ¬ n.Coprime D.natAbs → rationalKronecker D n = 0 := by
  letI : NeZero D.natAbs := by
    obtain ⟨a,u,rfl,hu,_⟩ := fundamental_split hD
    exact ⟨Int.natAbs_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by decide)) (by obtain ⟨k,hk⟩ := hu; omega))⟩
  let f (p : ℕ) : DirichletCharacter ℂ (rationalModulus D p) :=
    if h : p ∈ D.natAbs.primeFactors then (rational_restriction_primitive hD h).choose else 1
  have hf (p : ℕ) (h : p ∈ D.natAbs.primeFactors) :
      (f p).IsPrimitive ∧ (f p).IsQuadratic ∧ f p ≠ 1 ∧
        ∀ x : ℕ, f p x = (rationalRestriction D p x : ℂ) := by
    simp only [f, dif_pos h]
    exact (rational_restriction_primitive hD h).choose_spec
  have hc : ∀ p ∈ D.natAbs.primeFactors, ∀ q ∈ D.natAbs.primeFactors,
      p ≠ q → (rationalModulus D p).Coprime (rationalModulus D q) := by
    intro p hp q hq hn
    rw [rational_modulus_pow,rational_modulus_pow]
    exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq) hn
  obtain ⟨χ,hp,hq,hv⟩ := harmonic_crt_product _ _ (fundamental_conductor hD) hc f
    (fun p h => (hf p h).1) (fun p h => (hf p h).2.1)
  have he (n : ℕ) (hn : 0 < n) : χ n = (rationalKronecker D n : ℂ) := by
    rw [hv, rational_kronecker_product hD hn, Int.cast_prod]
    refine prod_congr rfl fun p h => ?_
    rw [(hf p h).2.2.2, rational_restriction_eq hD h]
  refine ⟨χ,hp,hq,he,fun n hn h => ?_⟩
  have hz := MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime n D.natAbs).mp h)
  rw [he n hn] at hz
  exact Int.cast_eq_zero.mp hz

end QuadraticTwists.Hilbert.Hecke
