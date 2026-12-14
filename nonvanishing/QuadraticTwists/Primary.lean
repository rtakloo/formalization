import QuadraticTwists.ScaledCoeff
import QuadraticTwists.ConductorSplit
import QuadraticTwists.Primitive
import Mathlib.Data.ZMod.QuotientRing

/-! # The primary character data

Use the Chinese remainder theorem to restrict the given character to
one component at a time, in each case setting the complementary
coordinates equal to one. No choice of local generators or Gauss sums
is required. The construction includes trivial factors of modulus one.
-/
noncomputable section
namespace QuadraticTwists.Scaled
open Finset Separation Separation.CRT Arithmetic

namespace Local

/-- Splitting the odd squarefree part into fields. -/
def primes {m : ℕ} (hm : Squarefree m) :
    ZMod m ≃+* (∀ p : m.primeFactors, ZMod p.val) := by
  have eq : m = ∏ p : m.primeFactors, p.val :=
    (Nat.prod_primeFactors_of_squarefree hm).symm.trans
      (prod_subtype m.primeFactors (fun _ => Iff.rfl) (fun p => p))
  refine (ZMod.ringEquivCongr eq).trans (ZMod.prodEquivPi
    (fun p : m.primeFactors => p.val) ?_)
  intro i j hij
  exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors i.property)
    (Nat.prime_of_mem_primeFactors j.property)).mpr (fun h => hij (Subtype.ext h))

/-- Restriction of a quadratic character takes values of order at most
two on every unit, even for the trivial character. -/
theorem on_units (D : Twist) {A : Type} [Monoid A] (i : A →* ZMod D.q)
    (x : A) (hx : IsUnit x) : D.χ (i x) * D.χ (i x) = 1 := by
  rw [← MulChar.mul_apply,← sq,D.quadratic,MulChar.one_apply (hx.map i)]

variable {D : Twist} {n q a d : ℕ} {S : Finset ℕ}

/-- The factors of the odd part not lying over g are periodic modulo
the quotient q. -/
def exterior (i : ZMod n →* ZMod D.q) (hn : n ∣ q) : Extra q where
  χ := D.χ.toMonoidHom.comp (i.comp (Int.castRingHom (ZMod n)).toMonoidHom)
  per x y h := by
    change D.χ (i x) = D.χ (i y)
    rw [(ZMod.intCast_eq_intCast_iff x y n).mpr
      (h.of_dvd (Int.natCast_dvd_natCast.mpr hn))]
  sq x h := on_units D i (x:ZMod n) (isUnit_residue.mpr
    (h.of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.mpr hn)))
  bound _ := D.χ.norm_le_one _

def dyadic (i : ZMod a →* ZMod D.q) (ha : a ≤ 8) (hd : d ∣ a) : Two a d where
  χ := D.χ.toMonoidHom.comp i
  quad := on_units D i
  bound _ := D.χ.norm_le_one _
  small := ha
  divides := hd

abbrev Coordinates (n a : ℕ) (S : Finset ℕ) :=
  (ZMod n × ZMod a) × (∀ p : S, ZMod p.val)

variable (e : ZMod D.q ≃+* Coordinates n a S)

def first : ZMod n →* ZMod D.q :=
  e.symm.toMonoidHom.comp ((MonoidHom.inl _ _).comp (MonoidHom.inl _ _))

def second : ZMod a →* ZMod D.q :=
  e.symm.toMonoidHom.comp ((MonoidHom.inl _ _).comp (MonoidHom.inr _ _))

def atPrime (p : S) : ZMod p.val →* ZMod D.q :=
  e.symm.toMonoidHom.comp ((MonoidHom.inr _ _).comp
    (MonoidHom.mulSingle (fun i : S => ZMod i.val) p))

variable [∀ p : S, Fact p.val.Prime]

/-- Nonunits at an odd prime give nonunits in the global modulus,
so this restriction extends by zero. -/
theorem prime_zero (p : S) : D.χ (atPrime e p 0) = 0 := by
  apply D.χ.map_nonunit
  intro hu
  have hi := ((hu.map e).map (MonoidHom.snd _ _)).map
    (Pi.evalMonoidHom (fun i : S => ZMod i.val) p)
  change IsUnit ((e (e.symm (1, Pi.mulSingle p (0 : ZMod p.val)))).2 p) at hi
  simp at hi

def oddPart (p : S) : Quad (ZMod p.val) where
  val := { D.χ.toMonoidHom.comp (atPrime e p) with map_zero' := prime_zero e p }
  sq x hx := on_units D (atPrime e p) x (isUnit_iff_ne_zero.mpr hx)

omit [∀ p : S, Fact p.val.Prime] in
theorem reassemble (x : ZMod n) (y : ZMod a) (z : ∀ p : S, ZMod p.val) :
    e.symm ((x,y),z) = first e x * second e y * ∏ p, atPrime e p (z p) := by
  let f : (∀ p : S, ZMod p.val) →* ZMod D.q :=
    e.symm.toMonoidHom.comp (MonoidHom.inr _ _)
  have h : f z = ∏ p, atPrime e p (z p) := by
    calc
      _ = f (∏ p, Pi.mulSingle p (z p)) := by rw [univ_prod_mulSingle]
      _ = _ := map_prod f _ _
  rw [← h]
  change _ = e.symm ((x,1),1) * e.symm ((1,y),1) * e.symm (1,z)
  rw [← map_mul,← map_mul]
  simp [Prod.mk_mul_mk]

theorem decompose (hn : n ∣ q) (ha : a ≤ 8) (hd : d ∣ a) :
    CharacterProduct (Gauss.data D).χ (dyadic (second e) ha hd)
      (exterior (first e) hn) (oddPart e) := by
  intro k
  change D.χ k = D.χ (first e k) * D.χ (second e k) * ∏ p, D.χ (atPrime e p k)
  have hk : (k : ZMod D.q) = e.symm (((k:ZMod n),(k:ZMod a)), fun p => (k:ZMod p.val)) := by
    exact (map_intCast e.symm k).symm
  rw [hk,reassemble,map_mul,map_mul,map_prod]

end Local

/-- Every primitive character of order dividing two has the exact
local data required by the separation argument, for every divisor of
the conductor. -/
theorem primary (D : Twist) : Primary (Gauss.data D) := by
  intro g hg
  change g ∈ D.q.divisors at hg
  obtain ⟨α,β,m,n,hg',hq',ha,_,_,hm,hn,hmn,hs⟩ := conductor_split D hg
  have hQ : D.q = (n * 2^(α+β)) * m := by
    calc
      D.q = g * (D.q/g) := (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg)).symm
      _ = _ := by rw [hq',hg',pow_add]; ring
  have hnp : n.Coprime (2^(α+β)) := (hn.pow_left _).symm
  have hmp : (n * 2^(α+β)).Coprime m := (hmn.mul_right (hm.pow_left _).symm).symm
  let e : ZMod D.q ≃+* Local.Coordinates n (2^(α+β)) m.primeFactors :=
    (ZMod.ringEquivCongr hQ).trans <| (ZMod.chineseRemainder hmp).trans <|
      RingEquiv.prodCongr (ZMod.chineseRemainder hnp) (Local.primes hs)
  let eg : ZMod g ≃+* ZMod (2^α) × (∀ p : m.primeFactors, ZMod p.val) :=
    (ZMod.ringEquivCongr hg').trans <| (ZMod.chineseRemainder (hm.pow_left α)).trans <|
      RingEquiv.prodCongr (RingEquiv.refl _) (Local.primes hs)
  have hd : 2^α ∣ (2^(α+β):ℕ) := Nat.pow_dvd_pow 2 (Nat.le_add_right _ _)
  have hnd : n ∣ D.q/g := by rw [hq']; exact dvd_mul_left _ _
  letI hp : ∀ p : m.primeFactors, Fact p.val.Prime :=
    fun p => ⟨Nat.prime_of_mem_primeFactors p.property⟩
  refine ⟨2^(α+β),2^α,inferInstance,inferInstance,m.primeFactors,hp,eg,
    Local.dyadic (Local.second e) ha hd,Local.exterior (Local.first e) hnd,?_⟩
  refine ⟨Local.oddPart e,⟨α+β,rfl⟩,?_,?_,?_,Local.decompose e hnd ha hd⟩
  · rw [hg']
    exact dvd_mul_right _ _
  · change ((2^(α+β):ℕ):ℤ) ∣ ((D.q/g:ℕ):ℤ) * ((2^α:ℕ):ℤ)
    rw [hq',← Nat.cast_mul, Int.natCast_dvd_natCast]
    exact ⟨n,by rw [pow_add]; ring⟩
  · rw [Nat.prod_primeFactors_of_squarefree hs,hg']
    exact Nat.le_mul_of_pos_left _ (by positivity)

end QuadraticTwists.Scaled
