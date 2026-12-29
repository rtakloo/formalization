import HilbertAdjointTwistSign
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Real.Sqrt

/-! §22, lines 5090–5113. Fundamental discriminants, the normalised
ramified Gauss factors and the finite root number in Corollary rational.
Use the elementary discriminant criterion (including D = 1). The
dyadic unit character is χ₄ for discriminant exponent two, and χ₈ or
χ₈' for exponent three according to the odd part modulo four. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset
open scoped Classical

def rationalFundamental (D : ℤ) : Prop :=
  (D % 4 = 1 ∧ Squarefree D.natAbs) ∨
  ∃ d : ℤ, D = 4*d ∧ (d % 4 = 2 ∨ d % 4 = 3) ∧ Squarefree d.natAbs

theorem fundamental_split {D : ℤ} (hD : rationalFundamental D) :
    ∃ (α : ℕ) (u : ℤ), D = 2^α*u ∧ Odd u ∧ Squarefree u.natAbs ∧
      ((α = 0 ∧ u % 4 = 1) ∨ (α = 2 ∧ u % 4 = 3) ∨ α = 3) := by
  rcases hD with ⟨hm,hs⟩ | ⟨d,rfl,hm,hs⟩
  · exact ⟨0,D,by simp,Int.odd_iff.mpr (by omega),hs,Or.inl ⟨rfl,hm⟩⟩
  rcases hm with hm | hm
  · have hd : d = 2*(d/2) := by omega
    have dvd : (d/2).natAbs ∣ d.natAbs := Int.natAbs_dvd_natAbs.mpr ⟨2,by omega⟩
    exact ⟨3,d/2,by norm_num; omega,Int.odd_iff.mpr (by omega),
      Squarefree.squarefree_of_dvd dvd hs,Or.inr (Or.inr rfl)⟩
  exact ⟨2,d,by norm_num,Int.odd_iff.mpr (by omega),hs,Or.inr (Or.inl ⟨rfl,hm⟩)⟩

/-- Values on units at ramified primes. At odd primes the Jacobi
symbol has prime denominator. -/
def rationalUnitChar (D : ℤ) (p : ℕ) (x : ℤ) : ℤ :=
  if p = 2 then
    if D % 8 = 4 then ZMod.χ₄ (x : ZMod 4)
    else if D % 32 = 8 then ZMod.χ₈ (x : ZMod 8) else ZMod.χ₈' (x : ZMod 8)
  else jacobiSym x p

theorem fundamental_two (u : ℤ) (hu : Odd u) (α : ℕ)
    (h : (α = 2 ∧ u % 4 = 3) ∨ α = 3) :
    rationalUnitChar (2^α*u) 2 (-1) = ZMod.χ₄ (u : ZMod 4) := by
  have h4 := ZMod.χ₄_int_three_mod_four (by norm_num : (-1:ℤ) % 4 = 3)
  have h8 := ZMod.χ₈_int_eq_if_mod_eight (-1)
  have h8' := ZMod.χ₈'_int_eq_if_mod_eight (-1)
  rw [Int.odd_iff] at hu
  rcases h with ⟨rfl,hm⟩ | rfl
  · rw [rationalUnitChar,if_pos rfl,if_pos (by norm_num; omega),h4,ZMod.χ₄_int_three_mod_four hm]
  rw [rationalUnitChar,if_pos rfl,if_neg (by norm_num)]
  by_cases h1 : u % 4 = 1
  · rw [if_pos (by norm_num; omega),h8,ZMod.χ₄_int_one_mod_four h1]
    norm_num
  rw [if_neg (by norm_num; omega),h8',ZMod.χ₄_int_three_mod_four (by omega : u % 4 = 3)]
  norm_num

theorem fundamental_finite_product (α : ℕ) (u : ℤ) (hu : Odd u)
    (h : (α = 0 ∧ u % 4 = 1) ∨ (α = 2 ∧ u % 4 = 3) ∨ α = 3) :
    (∏ p ∈ (2^α*u).natAbs.primeFactors, rationalUnitChar (2^α*u) p (-1)) =
      ZMod.χ₄ (u : ZMod 4) * ∏ p ∈ u.natAbs.primeFactors, ZMod.χ₄ (p : ZMod 4) := by
  have ho := Int.natAbs_odd.mpr hu
  have h2 : 2 ∉ u.natAbs.primeFactors := fun h =>
    (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors h))
  have oddprod (D : ℤ) : (∏ p ∈ u.natAbs.primeFactors, rationalUnitChar D p (-1)) =
      ∏ p ∈ u.natAbs.primeFactors, ZMod.χ₄ (p : ZMod 4) := by
    apply prod_congr rfl
    intro p hp
    have hne : p ≠ 2 := fun he => h2 (he ▸ hp)
    rw [rationalUnitChar,if_neg hne,
      jacobiSym.at_neg_one ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hne)]
  rcases h with ⟨rfl,hm⟩ | h
  · rw [pow_zero,one_mul,ZMod.χ₄_int_one_mod_four hm,one_mul,oddprod]
  have ha : α ≠ 0 := by omega
  have hz : u.natAbs ≠ 0 := by rw [Nat.odd_iff] at ho; omega
  rw [Int.natAbs_mul,Int.natAbs_pow,show (2:ℤ).natAbs = 2 from rfl,
    Nat.primeFactors_mul (by positivity) hz,Nat.primeFactors_prime_pow ha Nat.prime_two,
    show ({2} : Finset ℕ) ∪ u.natAbs.primeFactors = insert 2 u.natAbs.primeFactors by ext; simp,prod_insert h2,fundamental_two u hu α h,oddprod]

theorem fundamental_root {D : ℤ} (hD : rationalFundamental D) (m : ℕ) :
    (∏ p ∈ D.natAbs.primeFactors, rationalUnitChar D p (-1)) = Int.sign D ∧
    ((-1)^m * (∏ p ∈ D.natAbs.primeFactors, rationalUnitChar D p (-1)) = 1 ↔
      0 < (-1)^m * D) := by
  obtain ⟨α,u,rfl,hu,hs,h⟩ := fundamental_split hD
  rw [fundamental_finite_product α u hu h]
  refine ⟨?_,rational_sign_condition α m u hu hs⟩
  rw [neg_one_local_product u hu hs,Int.sign_mul,Int.sign_eq_one_of_pos
    (by positivity : 0 < (2:ℤ)^α),one_mul]

open AddChar

/-- Orthogonality on the residue ring allows composite prime powers,
including the two possible dyadic conductors. -/
theorem rational_gauss_square {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (ψ : AddChar (ZMod q) ℂ) (hc : χ.IsPrimitive) (hq : χ.IsQuadratic)
    (ha : ψ.IsPrimitive) :
    gaussSum χ ψ ^ 2 = χ (-1) * q := by
  calc
    gaussSum χ ψ ^ 2 = ∑ x, gaussSum χ (ψ.mulShift x) * ψ x := by
      simp_rw [gaussSum_mulShift_of_isPrimitive ψ hc,hq.inv]
      rw [pow_two]
      conv_lhs => lhs; unfold gaussSum
      rw [sum_mul]
      exact sum_congr rfl fun x _ => by ring
    _ = ∑ y, χ y * ∑ x, ψ (x * (y + 1)) := by
      simp only [gaussSum,mulShift_apply,sum_mul,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
      rw [mul_add,mul_one,map_add_eq_mul,mul_assoc]
    _ = χ (-1) * q := by
      simp_rw [sum_mulShift _ ha,add_eq_zero_iff_eq_neg,apply_ite,Nat.cast_zero,mul_zero]
      simp [ZMod.card]


open DirichletCharacter

/-- The last nontrivial layer of the units detects the exact
conductor. We use 3 modulo 4 and 5 modulo 8. -/
theorem rational_two_primitive (k : ℕ) (χ : DirichletCharacter ℂ (2^(k+1)))
    (hu : IsUnit (((2^k + 1 : ℕ)) : ZMod (2^(k+1))))
    (hn : χ ((2^k + 1 : ℕ) : ZMod (2^(k+1))) = -1) : χ.IsPrimitive := by
  have hd := conductor_dvd_level χ
  obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  by_cases h : j = k+1
  · exact he.trans (by rw [h])
  have hdiv : χ.conductor ∣ 2^k := by rw [he]; exact pow_dvd_pow 2 (by omega)
  have hk : hu.unit ∈ (ZMod.unitsMap hd).ker := by
    rw [MonoidHom.mem_ker,← Units.eq_iff,Units.val_one,ZMod.unitsMap_def,Units.coe_map,
      IsUnit.unit_spec,MonoidHom.coe_coe,map_natCast,Nat.cast_add,Nat.cast_one]
    rw [show ((2^k : ℕ) : ZMod χ.conductor) = 0 from (CharP.cast_eq_zero_iff (ZMod χ.conductor) χ.conductor _).mpr hdiv,
      zero_add]
  have hm := ((factorsThrough_iff_ker_unitsMap hd).mp (factorsThrough_conductor χ)) hk
  rw [MonoidHom.mem_ker,← Units.eq_iff,Units.val_one,MulChar.coe_toUnitHom,
    IsUnit.unit_spec,hn] at hm
  norm_num at hm

def rationalModulus (D : ℤ) (p : ℕ) : ℕ :=
  if p = 2 then if D % 8 = 4 then 4 else 8 else p

def rationalCharRealized (q : ℕ) (f : ℤ → ℤ) : Prop :=
  ∃ χ : DirichletCharacter ℂ q, χ.IsPrimitive ∧ χ.IsQuadratic ∧
    ∀ x : ℤ, χ x = (f x : ℂ)

theorem rational_unit_realized (D : ℤ) {p : ℕ} (hp : p.Prime) :
    rationalCharRealized (rationalModulus D p) (rationalUnitChar D p) := by
  by_cases h : p = 2
  · subst p
    rw [rationalModulus,if_pos rfl]
    by_cases hm : D % 8 = 4
    · rw [if_pos hm]
      unfold rationalCharRealized
      simp only [rationalUnitChar,if_true,if_pos hm]
      refine ⟨ZMod.χ₄.ringHomComp (Int.castRingHom ℂ),?_,ZMod.isQuadratic_χ₄.comp _,fun x => rfl⟩
      apply rational_two_primitive 1
      · exact (ZMod.isUnit_iff_coprime _ _).mpr (by decide)
      change ((ZMod.χ₄ ((3:ℕ) : ZMod 4) : ℤ) : ℂ) = -1
      rw [ZMod.χ₄_nat_three_mod_four (by decide : 3 % 4 = 3)]
      norm_num
    rw [if_neg hm]
    unfold rationalCharRealized
    simp only [rationalUnitChar,if_true,if_neg hm]
    by_cases he : D % 32 = 8
    · simp only [if_pos he]
      refine ⟨ZMod.χ₈.ringHomComp (Int.castRingHom ℂ),?_,ZMod.isQuadratic_χ₈.comp _,fun x => rfl⟩
      apply rational_two_primitive 2
      · exact (ZMod.isUnit_iff_coprime _ _).mpr (by decide)
      change ((ZMod.χ₈ ((5:ℕ) : ZMod 8) : ℤ) : ℂ) = -1
      rw [ZMod.χ₈_nat_eq_if_mod_eight]
      norm_num
    simp only [if_neg he]
    refine ⟨ZMod.χ₈'.ringHomComp (Int.castRingHom ℂ),?_,ZMod.isQuadratic_χ₈'.comp _,fun x => rfl⟩
    apply rational_two_primitive 2
    · exact (ZMod.isUnit_iff_coprime _ _).mpr (by decide)
    change ((ZMod.χ₈' ((5:ℕ) : ZMod 8) : ℤ) : ℂ) = -1
    rw [ZMod.χ₈'_nat_eq_if_mod_eight]
    norm_num
  letI : Fact p.Prime := ⟨hp⟩
  rw [rationalModulus,if_neg h]
  unfold rationalCharRealized
  simp only [rationalUnitChar,if_neg h]
  let χ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  refine ⟨χ,?_,(quadraticChar_isQuadratic _).comp _,fun x => ?_⟩
  · have hne : χ ≠ 1 := (MulChar.ringHomComp_ne_one_iff
      (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective)).mpr
        (quadraticChar_ne_one (by rw [ZMod.ringChar_zmod_n]; exact h))
    exact ((Nat.dvd_prime hp).mp (conductor_dvd_level χ)).resolve_left
      (fun he => hne ((eq_one_iff_conductor_eq_one hp.ne_zero).mpr he))
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  rfl


/-- The finite Fourier sum in the conductor normalization. -/
def rationalGauss (q : ℕ) (f : ℤ → ℤ) (ψ : AddChar (ZMod q) ℂ) : ℂ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    (∑ x : ZMod q, (f (x.val : ℤ) : ℂ) * ψ x) / (Real.sqrt q : ℂ)

theorem rational_gauss_normalized {q : ℕ} (hq : q ≠ 0) (f : ℤ → ℤ)
    (hf : rationalCharRealized q f) (ψ : AddChar (ZMod q) ℂ) (ha : ψ.IsPrimitive) :
    rationalGauss q f ψ ^ 2 = (f (-1) : ℂ) := by
  letI : NeZero q := ⟨hq⟩
  obtain ⟨χ,hc,hs,he⟩ := hf
  have hx (x : ZMod q) : (f (x.val : ℤ) : ℂ) = χ x := by
    rw [← he,Int.cast_natCast,ZMod.natCast_zmod_val]
  have ht : ((Real.sqrt q : ℝ) : ℂ)^2 = (q : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg q : 0 ≤ (q:ℝ))
  unfold rationalGauss
  rw [dif_neg hq]
  simp only [hx]
  change (gaussSum χ ψ / (Real.sqrt q : ℂ))^2 = _
  rw [div_pow,ht,rational_gauss_square χ ψ hc hs ha,mul_div_cancel_right₀ _
    (by exact_mod_cast hq : (q:ℂ) ≠ 0),← he,Int.cast_neg,Int.cast_one]

/-- At level primes the two factors have the same Steinberg
unramified sign δ = -η and opposite norm shifts. At the other
ramified primes the two unramified parameters are reciprocal.
The exponent of each unramified parameter is the conductor exponent. -/
def rationalExponent (D : ℤ) (p : ℕ) : ℕ :=
  if p = 2 then if D % 8 = 4 then 2 else 3 else 1

theorem rational_modulus_pow (D : ℤ) (p : ℕ) :
    rationalModulus D p = p ^ rationalExponent D p := by
  unfold rationalModulus rationalExponent
  by_cases h : p = 2
  · subst p
    split_ifs <;> norm_num
  simp [h]

def rationalPairedFactor (N : ℕ) (D : ℤ) (p : ℕ) (η : ℤˣ) (z g : ℂ) : ℂ :=
  let a := rationalExponent D p
  if p ∈ N.primeFactors then
    let δ : ℂ := -((η : ℤ) : ℂ)
    let t : ℂ := Real.sqrt p
    ((δ*t)^a * g) * ((δ*t⁻¹)^a * g)
  else (z^a * g) * ((z⁻¹)^a * g)

theorem rational_pair_cancel (N : ℕ) (D : ℤ) {p : ℕ} (hp : p.Prime) (η : ℤˣ)
    (z g : ℂ) (hz : p ∉ N.primeFactors → z ≠ 0) :
    rationalPairedFactor N D p η z g = g^2 := by
  have hδ : (-((η : ℤ) : ℂ)) * (-((η : ℤ) : ℂ)) = 1 := by
    rw [neg_mul_neg,← Int.cast_mul,← Units.val_mul,Int.units_mul_self,Units.val_one,Int.cast_one]
  have hs : (Real.sqrt p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)).ne'
  unfold rationalPairedFactor
  dsimp only
  split
  · rw [mul_mul_mul_comm,← mul_pow,mul_mul_mul_comm,hδ,mul_inv_cancel₀ hs,
      one_mul,one_pow,one_mul,pow_two]
  next h =>
    rw [mul_mul_mul_comm,← mul_pow,mul_inv_cancel₀ (hz h),one_pow,one_mul,pow_two]

/-- All primes of the level are ramified for the twist. The finite
product includes every prime of the level and discriminant exactly
once. The half-weight m gives the infinite factor i^(2m). -/
theorem rational_normalized_sign (N : ℕ) (D : ℤ) (hD : rationalFundamental D)
    (hN : (N : ℤ) ∣ D) (m : ℕ) (η : ℕ → ℤˣ) (z : ℕ → ℂ)
    (hz : ∀ p ∈ D.natAbs.primeFactors, p ∉ N.primeFactors → z p ≠ 0)
    (ψ : ∀ p, AddChar (ZMod (rationalModulus D p)) ℂ)
    (ha : ∀ p ∈ D.natAbs.primeFactors, (ψ p).IsPrimitive) :
    let B := ∏ p ∈ N.primeFactors ∪ D.natAbs.primeFactors,
      rationalPairedFactor N D p (η p) (z p)
        (rationalGauss (rationalModulus D p) (rationalUnitChar D p) (ψ p))
    B = (Int.sign D : ℂ) ∧ (Complex.I^(2*m) * B = 1 ↔ 0 < (-1)^m * D) := by
  intro B
  have hn : D.natAbs ≠ 0 := by
    obtain ⟨α,u,hd,hu,_⟩ := fundamental_split hD
    rw [hd,Int.natAbs_ne_zero]
    exact mul_ne_zero (by positivity) (by rintro rfl; simp at hu)
  have sub : N.primeFactors ⊆ D.natAbs.primeFactors := by
    have hd : N ∣ D.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hN
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      dvd_trans (Nat.dvd_of_mem_primeFactors hp) hd,hn⟩
  have eq : B = ((∏ p ∈ D.natAbs.primeFactors, rationalUnitChar D p (-1) : ℤ) : ℂ) := by
    unfold B
    rw [union_eq_right.mpr sub,Int.cast_prod]
    apply prod_congr rfl
    intro p hp
    have prime := Nat.prime_of_mem_primeFactors hp
    have hq : rationalModulus D p ≠ 0 := by
      rw [rational_modulus_pow]
      exact pow_ne_zero _ prime.ne_zero
    rw [rational_pair_cancel N D prime _ _ _ (hz p hp)]
    exact rational_gauss_normalized hq _ (rational_unit_realized D prime) _ (ha p hp)
  obtain ⟨hprod,hsign⟩ := fundamental_root hD m
  rw [eq,pow_mul,Complex.I_sq]
  refine ⟨by rw [hprod],?_⟩
  rw [← hsign]
  norm_cast


/-- The moduli of the primitive characters used in the local sums
recover the full conductor, with no dyadic factor when D is odd. -/
theorem fundamental_conductor {D : ℤ} (hD : rationalFundamental D) :
    (∏ p ∈ D.natAbs.primeFactors, rationalModulus D p) = D.natAbs := by
  obtain ⟨α,u,rfl,hu,hs,h⟩ := fundamental_split hD
  have ho := Int.natAbs_odd.mpr hu
  have h2 : 2 ∉ u.natAbs.primeFactors := fun h =>
    (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors h))
  have prododd (d : ℤ) : (∏ p ∈ u.natAbs.primeFactors, rationalModulus d p) = u.natAbs := by
    refine Eq.trans ?_ (Nat.prod_primeFactors_of_squarefree hs)
    exact prod_congr rfl fun p hp => if_neg (show p ≠ 2 from fun he => h2 (he ▸ hp))
  rcases h with ⟨rfl,_⟩ | h
  · rw [pow_zero,one_mul,prododd]
  have ha : α ≠ 0 := by omega
  have hz : u.natAbs ≠ 0 := by rw [Nat.odd_iff] at ho; omega
  rw [Int.natAbs_mul,Int.natAbs_pow,show (2:ℤ).natAbs = 2 from rfl,
    Nat.primeFactors_mul (by positivity) hz,Nat.primeFactors_prime_pow ha Nat.prime_two,
    show ({2} : Finset ℕ) ∪ u.natAbs.primeFactors = insert 2 u.natAbs.primeFactors by ext; simp,
    prod_insert h2,prododd,rationalModulus,if_pos rfl]
  rcases h with ⟨rfl,hm⟩ | rfl
  · rw [if_pos (by norm_num; omega)]
  rw [if_neg (by norm_num)]

end QuadraticTwists.Hilbert.Hecke
