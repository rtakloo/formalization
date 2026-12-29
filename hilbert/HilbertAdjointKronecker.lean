import HilbertAdjointFundamentalSign
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RepresentationTheory.Invariants
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! §22, lines 5100–5113. The unit components of the Kronecker character.
Use the Jacobi convention for odd positive denominators and the supplementary
law at 2. Realize local values by choosing CRT lifts of residues to the
global character. Both dyadic conductors are included. -/

noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset
open scoped Classical

theorem rational_odd_divisors (D u : ℤ) (hu : Odd u) (hs : Squarefree u.natAbs)
    (x : ℤ) :
    (∏ p ∈ u.natAbs.primeFactors, rationalUnitChar D p x) = jacobiSym x u.natAbs := by
  have ho := Int.natAbs_odd.mpr hu
  have h2 : 2 ∉ u.natAbs.primeFactors := fun h =>
    (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors h))
  have h := jacobiSym.list_prod_right (a := x) (l := u.natAbs.primeFactors.toList)
    (fun _ hn => (Nat.prime_of_mem_primeFactors (mem_toList.mp hn)).ne_zero)
  rw [prod_toList, Nat.prod_primeFactors_of_squarefree hs, prod_map_toList] at h
  rw [h]
  exact prod_congr rfl fun p hp => if_neg (show p ≠ 2 from fun he => h2 (he ▸ hp))

/-- Reciprocity with the sign of the odd part retained. -/
theorem rational_signed_reciprocity (u : ℤ) (hu : Odd u) (m : ℕ) (hm : Odd m) :
    jacobiSym u m = (if u % 4 = 1 then 1 else ZMod.χ₄ (m : ZMod 4)) *
      jacobiSym m u.natAbs := by
  have h := jacobiSym.quadratic_reciprocity_if
    (Nat.odd_iff.mp (Int.natAbs_odd.mpr hu)) (Nat.odd_iff.mp hm)
  rw [Int.odd_iff] at hu
  rw [Nat.odd_iff] at hm
  by_cases he : u < 0
  · calc
      jacobiSym u m = jacobiSym (-(u.natAbs:ℤ)) m := congrArg (jacobiSym · m) (by omega)
      _ = _ := by
        rw [jacobiSym.neg _ (Nat.odd_iff.mpr hm), ← h, ZMod.χ₄_nat_eq_if_mod_four]
        split_ifs <;> omega
  calc
    jacobiSym u m = jacobiSym (u.natAbs:ℤ) m := congrArg (jacobiSym · m) (by omega)
    _ = _ := by
      rw [← h, ZMod.χ₄_nat_eq_if_mod_four]
      split_ifs <;> omega

theorem rational_ramified_two_product (α : ℕ) (ha : α ≠ 0) (u : ℤ)
    (hu : Odd u) (hs : Squarefree u.natAbs) (x : ℤ) :
    (∏ p ∈ (2^α*u).natAbs.primeFactors, rationalUnitChar (2^α*u) p x) =
      rationalUnitChar (2^α*u) 2 x * jacobiSym x u.natAbs := by
  have ho := Int.natAbs_odd.mpr hu
  have h2 : 2 ∉ u.natAbs.primeFactors := fun h =>
    (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors h))
  have hz : u.natAbs ≠ 0 := by rw [Nat.odd_iff] at ho; omega
  rw [Int.natAbs_mul,Int.natAbs_pow,show (2:ℤ).natAbs = 2 from rfl,
    Nat.primeFactors_mul (by positivity) hz,Nat.primeFactors_prime_pow ha Nat.prime_two,
    show ({2} : Finset ℕ) ∪ u.natAbs.primeFactors = insert 2 u.natAbs.primeFactors by ext; simp,
    prod_insert h2, rational_odd_divisors _ u hu hs]

theorem rational_kronecker_odd {D : ℤ} (hD : rationalFundamental D) (m : ℕ) (hm : Odd m) :
    (∏ p ∈ D.natAbs.primeFactors, rationalUnitChar D p m) = jacobiSym D m := by
  obtain ⟨α,u,rfl,hu,hs,h⟩ := fundamental_split hD
  have h8 : ZMod.χ₈ (m : ZMod 8)^2 = 1 := by
    rw [ZMod.χ₈_nat_eq_if_mod_eight, Nat.odd_iff.mp hm]
    split_ifs <;> norm_num <;> contradiction
  rcases h with ⟨rfl,h1⟩ | h
  · rw [pow_zero,one_mul,rational_odd_divisors _ u hu hs,
      rational_signed_reciprocity u hu m hm,if_pos h1,one_mul]
  rw [rational_ramified_two_product α (by omega) u hu hs,
    jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym.at_two hm,
    rational_signed_reciprocity u hu m hm, rationalUnitChar,if_pos rfl]
  rcases h with ⟨rfl,h3⟩ | rfl
  · rw [if_pos (by norm_num; omega), if_neg (by omega : u % 4 ≠ 1), h8, one_mul, Int.cast_natCast]
  rw [if_neg (by norm_num), pow_succ (ZMod.χ₈ (m : ZMod 8)) 2, h8, one_mul, ZMod.χ₈'_int_eq_χ₄_mul_χ₈]
  simp only [Int.cast_natCast]
  by_cases hh : u % 4 = 1
  · rw [if_pos hh, if_pos (by norm_num; omega)]
    ring
  rw [if_neg hh, if_neg (by norm_num; omega)]
  ring


theorem rational_kronecker_two {D : ℤ} (hD : rationalFundamental D) :
    (∏ p ∈ D.natAbs.primeFactors, rationalUnitChar D p 2) = ZMod.χ₈ (D : ZMod 8) := by
  obtain ⟨α,u,rfl,hu,hs,h⟩ := fundamental_split hD
  rcases h with ⟨rfl,_⟩ | h
  · rw [pow_zero,one_mul,rational_odd_divisors _ u hu hs,
      jacobiSym.at_two (Int.natAbs_odd.mpr hu), ZMod.χ₈_nat_eq_if_mod_eight,
      ZMod.χ₈_int_eq_if_mod_eight]
    split_ifs <;> omega
  rw [rational_ramified_two_product α (by omega) u hu hs,
    rationalUnitChar, if_pos rfl, ZMod.χ₈_int_eq_if_mod_eight (2^α*u),
    if_pos (show (2^α*u) % 2 = 0 by rcases h with ⟨rfl,_⟩ | rfl <;> norm_num <;> omega)]
  simp only [ZMod.χ₄_int_eq_if_mod_four, ZMod.χ₈_int_eq_if_mod_eight,
    ZMod.χ₈'_int_eq_if_mod_eight]
  norm_num

theorem rational_unit_mul (D : ℤ) (p : ℕ) (x y : ℤ) :
    rationalUnitChar D p (x*y) = rationalUnitChar D p x * rationalUnitChar D p y := by
  unfold rationalUnitChar
  split_ifs <;> simp only [Int.cast_mul,map_mul,jacobiSym.mul_left]

/-- Values of the product on all positive denominators, with the
standard Kronecker value at 2. No coprimality restriction. -/
theorem rational_kronecker_value {D : ℤ} (hD : rationalFundamental D)
    (a m : ℕ) (hm : Odd m) :
    (∏ p ∈ D.natAbs.primeFactors, rationalUnitChar D p ((2^a*m:ℕ) : ℤ)) =
      ZMod.χ₈ (D : ZMod 8)^a * jacobiSym D m := by
  induction a with
  | zero => simpa using rational_kronecker_odd hD m hm
  | succ a ih =>
    rw [pow_succ',mul_assoc,Nat.cast_mul, Nat.cast_ofNat]
    simp_rw [rational_unit_mul]
    rw [prod_mul_distrib,rational_kronecker_two hD,ih,pow_succ',mul_assoc]

/-- Assignment of residues for a single component, the other components
being the identity. -/
def rationalResidueLift (D : ℤ) (p x n : ℕ) : Prop :=
  0 < n ∧ ∀ q ∈ D.natAbs.primeFactors,
    n ≡ (if q = p then x else 1) [MOD rationalModulus D q]

theorem rational_residue_lift (D : ℤ) (p x : ℕ) :
    ∃ n : ℕ, rationalResidueLift D p x n := by
  let S := D.natAbs.primeFactors
  let a := fun q : ℕ => if q = p then x else 1
  have hn (q) (hq : q ∈ S) : rationalModulus D q ≠ 0 := by
    rw [rational_modulus_pow]
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero
  have hc : Set.Pairwise (↑S) (fun i j => Nat.Coprime (rationalModulus D i)
      (rationalModulus D j)) := by
    intro i hi j hj h
    rw [rational_modulus_pow,rational_modulus_pow]
    exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hi)
      (Nat.prime_of_mem_primeFactors hj) h
  obtain ⟨n,h⟩ := Nat.chineseRemainderOfFinset a (rationalModulus D) S hn hc
  let M := ∏ q ∈ S, rationalModulus D q
  have hp : 0 < M := Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr hn)
  refine ⟨n+M,by omega,?_⟩
  intro q hq
  have he : M ≡ 0 [MOD rationalModulus D q] := Nat.modEq_zero_iff_dvd.mpr
    (dvd_prod_of_mem _ hq)
  simpa [a] using (h q hq).add he


/-- Kronecker symbol on positive denominators (only positive arguments
are used below). Independence of the decomposition follows for fundamental
discriminants from rational_kronecker_value. -/
def rationalKronecker (D : ℤ) (n : ℕ) : ℤ :=
  if h : n ≠ 0 then
    let a := (Nat.exists_eq_two_pow_mul_odd h).choose
    let m := (Nat.exists_eq_two_pow_mul_odd h).choose_spec.choose
    ZMod.χ₈ (D : ZMod 8)^a * jacobiSym D m
  else 0

theorem rational_kronecker_product {D : ℤ} (hD : rationalFundamental D)
    {n : ℕ} (hn : 0 < n) :
    rationalKronecker D n = ∏ p ∈ D.natAbs.primeFactors, rationalUnitChar D p n := by
  unfold rationalKronecker
  rw [dif_pos hn.ne']
  have h := (Nat.exists_eq_two_pow_mul_odd hn.ne').choose_spec.choose_spec
  exact (rational_kronecker_value hD _ _ h.1).symm.trans
    (congrArg (fun k : ℕ => ∏ p ∈ D.natAbs.primeFactors, rationalUnitChar D p k) h.2.symm)

theorem rational_kronecker_component {D : ℤ} (hD : rationalFundamental D)
    {p x n : ℕ} (hp : p ∈ D.natAbs.primeFactors) (hl : rationalResidueLift D p x n) :
    rationalKronecker D n = rationalUnitChar D p x := by
  rw [rational_kronecker_product hD hl.1]
  have he (q) (hq : q ∈ D.natAbs.primeFactors) :
      rationalUnitChar D q n = if q = p then rationalUnitChar D p x else 1 := by
    obtain ⟨χ,_,_,hv⟩ := rational_unit_realized D (Nat.prime_of_mem_primeFactors hq)
    have hc := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hl.2 q hq)
    apply Int.cast_injective (α := ℂ)
    rw [← hv,Int.cast_natCast,hc]
    split
    · subst q
      rw [← hv,Int.cast_natCast]
    rw [Nat.cast_one,map_one,Int.cast_one]
  rw [prod_congr rfl he,prod_ite_eq' _ _ _, if_pos hp]

/-- Lift the local residue to a positive integer and evaluate the global
symbol. Nonunits receive zero from the same construction. -/
def rationalRestriction (D : ℤ) (p x : ℕ) : ℤ :=
  rationalKronecker D (rational_residue_lift D p x).choose

theorem rational_restriction_eq {D : ℤ} (hD : rationalFundamental D)
    {p : ℕ} (hp : p ∈ D.natAbs.primeFactors) (x : ℕ) :
    rationalRestriction D p x = rationalUnitChar D p x :=
  rational_kronecker_component hD hp (rational_residue_lift D p x).choose_spec

theorem rational_restriction_primitive {D : ℤ} (hD : rationalFundamental D)
    {p : ℕ} (hp : p ∈ D.natAbs.primeFactors) :
    ∃ χ : DirichletCharacter ℂ (rationalModulus D p),
      χ.IsPrimitive ∧ χ.IsQuadratic ∧ χ ≠ 1 ∧
      ∀ x : ℕ, χ x = (rationalRestriction D p x : ℂ) := by
  obtain ⟨χ,hc,hq,hv⟩ := rational_unit_realized D (Nat.prime_of_mem_primeFactors hp)
  have hgt : 1 < rationalModulus D p := by
    have h := (Nat.prime_of_mem_primeFactors hp).one_lt
    unfold rationalModulus
    split_ifs <;> omega
  refine ⟨χ,hc,hq,?_,fun x => ?_⟩
  · intro h
    have he := (DirichletCharacter.eq_one_iff_conductor_eq_one (by omega : rationalModulus D p ≠ 0)).mp h
    rw [show χ.conductor = _ from hc] at he
    omega
  rw [rational_restriction_eq hD hp, ← hv,Int.cast_natCast]


section Padic
variable {p : ℕ} [Fact p.Prime]

/-- Reduction of actual p-adic integers at the conductor. -/
def rationalReduction (D : ℤ) (p : ℕ) [Fact p.Prime] :
    ℤ_[p] →+* ZMod (rationalModulus D p) :=
  (ZMod.castHom (rational_modulus_pow D p).dvd _).comp
    (PadicInt.toZModPow (rationalExponent D p))

theorem rational_reduction_units (D : ℤ) (a : (ZMod (rationalModulus D p))ˣ) :
    ∃ u : ℤ_[p]ˣ, rationalReduction D p u = a := by
  have hd : p ∣ rationalModulus D p := by
    rw [rational_modulus_pow]
    exact dvd_pow_self _ (by unfold rationalExponent; split_ifs <;> decide)
  letI : NeZero (rationalModulus D p) := ⟨by rw [rational_modulus_pow]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let n := (a : ZMod (rationalModulus D p)).val
  have hc : (n : ZMod (rationalModulus D p)) = a := ZMod.natCast_zmod_val _
  have hu : IsUnit (n : ℤ_[p]) := by
    apply Classical.byContradiction; intro hn
    have hk : (n : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := hn
    rw [← PadicInt.ker_toZMod,RingHom.mem_ker,map_natCast] at hk
    have hz := a.isUnit.map (ZMod.castHom hd (ZMod p))
    rw [← hc,map_natCast,hk] at hz
    exact not_isUnit_zero hz
  exact ⟨hu.unit,by rw [IsUnit.unit_spec,map_natCast,hc]⟩

/-- In the reciprocity description of a ramified twist of an unramified
Weil representation, the units act by the character alone. -/
def rationalUnitAction (D : ℤ) (p : ℕ) [Fact p.Prime]
    (χ : DirichletCharacter ℂ (rationalModulus D p))
    (V : Type*) [AddCommGroup V] [Module ℂ V] : Representation ℂ ℤ_[p]ˣ V where
  toFun u := χ (rationalReduction D p u) • (1 : Module.End ℂ V)
  map_one' := by simp
  map_mul' := by
    intro u v
    ext x
    simp [mul_smul]
    exact smul_comm _ _ _

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem rational_unit_invariants (D : ℤ)
    (χ : DirichletCharacter ℂ (rationalModulus D p)) (hne : χ ≠ 1) :
    (rationalUnitAction D p χ V).invariants = ⊥ := by
  obtain ⟨a,ha⟩ := MulChar.ne_one_iff.mp hne
  obtain ⟨u,hu⟩ := rational_reduction_units D a
  refine eq_bot_iff.mpr fun v hv => ?_
  have he := (Representation.mem_invariants _ v).mp hv u
  have hz : (χ a - 1) • v = 0 := by
    rw [sub_smul,one_smul,sub_eq_zero,← hu]
    simpa [rationalUnitAction] using he
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ha)

/-- The determinant correction is 1 for every induced endomorphism
on the quotient of invariants by the invariants in the kernel of N. -/
theorem rational_monodromy_det (D : ℤ)
    (χ : DirichletCharacter ℂ (rationalModulus D p)) (hne : χ ≠ 1)
    (N : Module.End ℂ V) :
    let I := (rationalUnitAction D p χ V).invariants
    let Q := I ⧸ (LinearMap.ker N).comap I.subtype
    ∀ F : Module.End ℂ Q, LinearMap.det F = 1 := by
  intro I Q F
  have hI : I = ⊥ := rational_unit_invariants D χ hne
  haveI : Subsingleton Q := by
    apply Submodule.subsingleton_quotient_iff_eq_top.mpr
    refine eq_top_iff.mpr fun x _ => ?_
    have hx : (x : V) = 0 := by
      have hh : (x : V) ∈ (⊥ : Submodule ℂ V) := (le_of_eq hI) x.property
      rwa [Submodule.mem_bot] at hh
    change N x = 0
    rw [hx,map_zero]
  exact LinearMap.det_eq_one_of_subsingleton F

end Padic


open MeasureTheory
section LocalFourier
variable {p : ℕ} [Fact p.Prime]

theorem rational_reduction_continuous (D : ℤ) (f : ZMod (rationalModulus D p) → ℂ) :
    Continuous (fun z : ℤ_[p] => f (rationalReduction D p z)) := by
  rw [continuous_iff_continuousAt]
  intro z
  rw [Metric.continuousAt_iff]
  intro ε hε
  let a := rationalExponent D p
  refine ⟨(p:ℝ)^(-(a:ℤ)),by have hp := (Fact.out : p.Prime).pos; positivity,?_⟩
  intro y hy
  rw [dist_eq_norm] at hy
  have h := (PadicInt.norm_le_pow_iff_mem_span_pow (y-z) a).mp hy.le
  rw [← PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,sub_eq_zero] at h
  have he : rationalReduction D p y = rationalReduction D p z := by
    unfold rationalReduction
    rw [RingHom.comp_apply,RingHom.comp_apply,h]
  rwa [he,dist_self]

variable [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (μ : Measure ℤ_[p]) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

/-- Evaluate a conductor-quotient integral with self-dual additive
normalization vol(Z_p)=1 by averaging over integral translates. -/
theorem rational_reduction_integral (D : ℤ) [NeZero (rationalModulus D p)]
    (f : ZMod (rationalModulus D p) → ℂ) :
    (rationalModulus D p : ℂ) * (∫ x, f (rationalReduction D p x) ∂μ) =
      ∑ x, f x := by
  let q := rationalModulus D p
  let g := fun x : ℤ_[p] => f (rationalReduction D p x)
  have hc : Continuous g := rational_reduction_continuous D f
  have h (x : ℤ_[p]) : ∑ j : ZMod q, g ((j.val : ℤ_[p]) + x) = ∑ j, f j := by
    simp only [g,map_add,map_natCast,ZMod.natCast_zmod_val]
    exact Equiv.sum_comp (Equiv.addRight (rationalReduction D p x)) f
  calc
    _ = ∑ _j : ZMod q, ∫ x, g x ∂μ := by simp [ZMod.card,nsmul_eq_mul,q,g]
    _ = ∑ j : ZMod q, ∫ x, g ((j.val : ℤ_[p]) + x) ∂μ :=
      sum_congr rfl fun j _ => (integral_add_left_eq_self g _).symm
    _ = ∫ x, ∑ j : ZMod q, g ((j.val : ℤ_[p]) + x) ∂μ := by
      rw [integral_finset_sum]
      intro j _
      exact (hc.comp (continuous_const.add continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    _ = _ := by simp_rw [h]; simp

end LocalFourier


section Epsilon
variable {p : ℕ} [Fact p.Prime]
variable [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (μ : Measure ℤ_[p]) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

/-- The normalized ramified character integral on the conductor shell
after x=p^(-a)y. Compare Schmidt, Some remarks on local newforms for
GL(2), §1.1 (5)–(6), with c(ψ)=0 and q=p^a the conductor modulus here.
The factor √q is from dx=q dy and |x|^(-1/2)=1/√q. The quadratic
unit character equals its inverse and is extended by zero off the
units. The uniformizer value δ of the quadratic character is retained.
The minus sign in the exponential pairs with positive frequency at
the real place. -/
def rationalShellFactor (D : ℤ) [NeZero (rationalModulus D p)] (δ : ℂ) : ℂ :=
  δ ^ rationalExponent D p * (Real.sqrt (rationalModulus D p) : ℂ) *
    ∫ y, (rationalRestriction D p (rationalReduction D p y).val : ℂ) *
      ZMod.stdAddChar (-(rationalReduction D p y)) ∂μ

theorem rational_shell_square {D : ℤ} (hD : rationalFundamental D)
    (hp : p ∈ D.natAbs.primeFactors) [NeZero (rationalModulus D p)]
    (δ : ℂ) (hδ : δ^2 = 1) :
    rationalShellFactor μ D δ ^ 2 = (rationalUnitChar D p (-1) : ℂ) := by
  let q := rationalModulus D p
  let ψ : AddChar (ZMod q) ℂ := ZMod.stdAddChar.mulShift (-1)
  have hψ : ψ.IsPrimitive := by
    apply AddChar.zmod_char_primitive_of_eq_one_only_at_zero
    intro t ht
    have he : ZMod.stdAddChar (-t) = ZMod.stdAddChar (0 : ZMod q) := by
      simpa [ψ,AddChar.mulShift_apply] using ht
    exact neg_eq_zero.mp (ZMod.injective_stdAddChar he)
  have hn : q ≠ 0 := NeZero.ne _
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast hn
  let g : ZMod q → ℂ := fun x => (rationalRestriction D p x.val : ℂ) * ZMod.stdAddChar (-x)
  have hg : (∑ x, g x)^2 = (rationalUnitChar D p (-1) : ℂ) * q := by
    obtain ⟨χ,hc,hs,he⟩ := rational_unit_realized D (Fact.out : p.Prime)
    have hv (x : ZMod q) : g x = χ x * ψ x := by
      unfold g ψ
      rw [rational_restriction_eq hD hp,← he, Int.cast_natCast, ZMod.natCast_zmod_val,
        AddChar.mulShift_apply,neg_one_mul]
    simp_rw [hv]
    change gaussSum χ ψ ^ 2 = _
    rw [rational_gauss_square χ ψ hc hs hψ,← he,Int.cast_neg,Int.cast_one]
  have hr : (Real.sqrt q : ℂ)^2 = (q:ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg q : 0 ≤ (q:ℝ))
  rw [← rational_reduction_integral μ D g,mul_pow] at hg
  unfold rationalShellFactor
  rw [mul_pow,mul_pow,← pow_mul,mul_comm (rationalExponent D p),pow_mul,hδ,one_pow,
    one_mul,hr]
  apply mul_right_cancel₀ hq
  convert hg using 1
  change ((q : ℂ) * (∫ x, g (rationalReduction D p x) ∂μ)^2) * q = _
  ring

theorem rational_shell_root {D : ℤ} (hD : rationalFundamental D)
    (hp : p ∈ D.natAbs.primeFactors) [NeZero (rationalModulus D p)]
    (δ : ℂ) (hδ : δ^2 = 1) (N : ℕ) (η : ℤˣ) (z : ℂ)
    (hz : p ∉ N.primeFactors → z ≠ 0) :
    rationalPairedFactor N D p η z (rationalShellFactor μ D δ) =
      (rationalUnitChar D p (-1) : ℂ) := by
  rw [rational_pair_cancel N D (Fact.out : p.Prime) _ _ _ hz,
    rational_shell_square μ hD hp δ hδ]

end Epsilon



/-- Exact conductor on the unit filtration, with level zero all units. -/
theorem rational_padic_conductor {p : ℕ} [Fact p.Prime] (D : ℤ)
    (χ : DirichletCharacter ℂ (rationalModulus D p)) (hc : χ.IsPrimitive) (n : ℕ) :
    (∀ u : ℤ_[p]ˣ, PadicInt.toZModPow n (u : ℤ_[p]) = 1 →
      χ (rationalReduction D p u) = 1) ↔ rationalExponent D p ≤ n := by
  let a := rationalExponent D p
  have hp := (Fact.out : p.Prime)
  have he := rational_modulus_pow D p
  haveI : NeZero (rationalModulus D p) := ⟨by rw [he]; exact pow_ne_zero _ hp.ne_zero⟩
  constructor
  · intro h
    by_contra! hn
    have hd : p^n ∣ rationalModulus D p := by rw [he]; exact pow_dvd_pow p hn.le
    have hf : χ.FactorsThrough (p^n) := by
      rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hd]
      intro b hb
      obtain ⟨u,hu⟩ := rational_reduction_units D b
      rw [MonoidHom.mem_ker,← Units.eq_iff,Units.val_one,ZMod.unitsMap_def,Units.coe_map,
        MonoidHom.coe_coe,← hu] at hb
      rw [MonoidHom.mem_ker,← Units.eq_iff,Units.val_one,MulChar.coe_toUnitHom,← hu]
      apply h u
      rw [← PadicInt.zmod_cast_comp_toZModPow n a hn.le]
      unfold rationalReduction at hb
      rw [← RingHom.comp_apply, ← RingHom.comp_assoc, ZMod.castHom_comp] at hb
      exact hb
    have hl : χ.conductor ≤ p^n := Nat.sInf_le (show p^n ∈ χ.conductorSet from hf)
    rw [show χ.conductor = _ from hc,he] at hl
    exact (not_lt_of_ge hl) (Nat.pow_lt_pow_right hp.one_lt hn)
  intro hn u hu
  unfold rationalReduction
  rw [RingHom.comp_apply, ← PadicInt.zmod_cast_comp_toZModPow a n hn,
    RingHom.comp_apply,hu,map_one,map_one,map_one]

end QuadraticTwists.Hilbert.Hecke

