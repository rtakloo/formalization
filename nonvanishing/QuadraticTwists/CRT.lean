import QuadraticTwists.Separation

/-!
# CRT reduction of the lifts in §7

The free coordinate z parametrizes the inverse lifts r = r₀ + C z
modulo g C. For odd residue characteristics the reindexing uses
r⁻¹ if C is a unit and t₀ + q₀ z otherwise.
-/

open Finset
noncomputable section
namespace QuadraticTwists.Separation.CRT

/-- A residue modulo gC lies over the fixed inverse class given by B
if and only if it is a unique lift indexed by a residue modulo g. -/
def Fiber (g C : ℕ) (q B : ℤ) :=
  {r : ZMod (g*C) // ∃ h : ℤ, (h : ZMod (g*C)) = r ∧ (C:ℤ) ∣ q*h+B}

variable {g C : ℕ} [NeZero g] [NeZero C] {q B r₀ : ℤ}

def parametrization (g C : ℕ) [NeZero g] [NeZero C] (q B r₀ : ℤ)
    (hr : (C:ℤ) ∣ q*r₀ + B) (z : ZMod g) : Fiber g C q B :=
  ⟨((r₀ + C*(z.val:ℤ) : ℤ) : ZMod (g*C)), _,rfl,by
    obtain ⟨t,ht⟩ := hr
    exact ⟨t+q*z.val,by linear_combination ht⟩⟩

theorem inverse_fiber (hq : IsCoprime (C:ℤ) q) (hr : (C:ℤ) ∣ q*r₀ + B) :
    Function.Bijective (parametrization g C q B r₀ hr) := by
  have hc : (C:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne C
  constructor
  · intro z w h
    have he : ((r₀ + C*(z.val:ℤ) : ℤ) : ZMod (g*C)) =
        ((r₀ + C*(w.val:ℤ) : ℤ) : ZMod (g*C)) := congrArg Subtype.val h
    obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp he
    rw [Nat.cast_mul] at hk
    have h₁ : ((z.val:ℤ) : ZMod g) = ((w.val:ℤ) : ZMod g) := by
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mpr
      refine ⟨k,?_⟩
      apply mul_left_cancel₀ hc
      linear_combination hk
    simpa using h₁
  · rintro ⟨r,h,rfl,hh⟩
    have hd : (C:ℤ) ∣ h - r₀ := by
      apply hq.dvd_of_dvd_mul_left
      convert dvd_sub hh hr using 1
      ring
    obtain ⟨k,hk⟩ := hd
    refine ⟨(k : ZMod g),Subtype.ext ?_⟩
    change ((r₀+C*(((k : ZMod g).val):ℤ) : ℤ) : ZMod (g*C)) = (h:ZMod (g*C))
    have he : (((k:ZMod g).val:ℤ) : ZMod g) = (k:ZMod g) := by simp
    obtain ⟨m,hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp he
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mpr
    refine ⟨m,?_⟩
    rw [Nat.cast_mul]
    linear_combination hk + (C:ℤ)*hm


variable {F : Type} [Field F] [DecidableEq F]
def coord (C q r t z : F) := if C = 0 then t + q*z else (r+C*z)⁻¹

theorem coord_bij (C q r t : F) (hq : C = 0 → q ≠ 0) :
    Function.Bijective (coord C q r t) := by
  unfold coord
  by_cases hc : C = 0
  · simp only [hc,if_true]
    exact lift_permutation t _ (isUnit_iff_ne_zero.mpr (hq hc))
  · simp only [hc,if_false]
    exact (Equiv.inv F).bijective.comp (lift_permutation r _ (isUnit_iff_ne_zero.mpr hc))

def term (χ : Quad F) (q A B C D v y : F) : ℂ :=
  (if C = 0 ∨ y = 0 then 0 else χ.val ((q*v*y+A)*(q/y+B))) +
  (if C = 0 then χ.val ((-B)*y*(D+A*y)) else 0)

theorem term_eq (χ : Quad F) {q A B C D v h r s t : F}
    (hB : C = 0 → B ≠ 0) (he : h*r = 1)
    (hs : C*s = q*v*h+A) (ht : C*t = q*r+B) (hl : s*(C*t-B) = D+A*t) :
    term χ q A B C D v (if C = 0 then t else r⁻¹) = χ.val s * χ.val t := by
  by_cases hc : C = 0
  · simp only [term,hc,true_or,if_true,zero_add]
    exact (ramified_quotient χ hc (hB hc) hl).symm
  · have hr := right_ne_zero_of_mul_eq_one he
    have hh := eq_inv_of_mul_eq_one_left he
    simp only [term,hc,false_or,if_false,inv_ne_zero hr,add_zero,div_inv_eq_mul]
    rw [← hh]
    exact (plain_quotient χ hc hs ht).symm

theorem term_zero (χ : Quad F) {q A B C D v t : F}
    (hB : C = 0 → B ≠ 0) (ht : C*t = q*0+B) :
    term χ q A B C D v (if C = 0 then t else (0:F)⁻¹) = 0 := by
  have hc : C ≠ 0 := by
    intro h
    exact hB h (by simpa [h] using ht.symm)
  simp [term,hc]

theorem sum_term [Fintype F] (χ : Quad F) (q A B C D v r t : F) (hq : C=0 → q≠0) :
    (∑ z, term χ q A B C D v (coord C q r t z)) =
      plain χ q (A,B) (C,D) v + ramified χ (A,B) (C,D) v := by
  refine (Equiv.sum_comp (Equiv.ofBijective _ (coord_bij C q r t hq)) (term χ q A B C D v)).trans ?_
  unfold term
  exact sum_add_distrib

/-- The lift relation expressed directly with the prescribed D. -/
theorem lift_relation {g C q A B D h r s t v : ℤ}
    (hc : C ≠ 0) (eqn : A*B+C*D=q^2*v)
    (hs : C*s=q*v*h+A) (ht : C*t=q*r+B)
    (hi : h*r ≡ 1 [ZMOD g*C]) :
    s*(C*t-B) ≡ D+A*t [ZMOD g] := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hi
  apply Int.modEq_iff_dvd.mpr
  refine ⟨q^2*v*k,?_⟩
  apply mul_left_cancel₀ hc
  linear_combination eqn - (C*t-B)*hs - (q*v*h)*ht + (q^2*v)*hk

theorem isUnit_residue {N : ℕ} {r : ℤ} :
    IsUnit (r : ZMod N) ↔ IsCoprime r (N:ℤ) := by
  rw [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨k,rfl⟩ := ZMod.intCast_surjective b
    have he : ((r*k:ℤ) : ZMod N) = ((1:ℤ) : ZMod N) := by simpa using hb
    obtain ⟨l,hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp he
    exact ⟨k,l,by linarith only [hl]⟩
  · rintro ⟨a,b,h⟩
    refine ⟨(a:ZMod N),?_⟩
    have he := congrArg (fun x : ℤ => (x:ZMod N)) h
    simpa [mul_comm] using he

omit [NeZero g] [NeZero C] in
theorem unit_lift {r : ℤ} (hr : (C:ℤ) ∣ q*r+B) (hb : IsCoprime B (C:ℤ)) :
    IsUnit (r:ZMod (g*C)) ↔ IsUnit (r:ZMod g) := by
  obtain ⟨t,ht⟩ := hr
  have hr' : IsCoprime r (C:ℤ) := by
    have := hb.add_mul_right_left (-t)
    rw [show B + -t * (C:ℤ) = (-q)*r by linarith only [ht]] at this
    exact this.of_mul_left_right
  rw [isUnit_residue,isUnit_residue,Nat.cast_mul]
  exact ⟨fun h => h.of_mul_right_left,fun h => h.mul_right hr'⟩


variable {I : Type} {S : I → Type} [∀ i, Field (S i)] [∀ i, DecidableEq (S i)]
variable {U : Type} [CommRing U]

omit [NeZero g] [∀ i, DecidableEq (S i)] in
theorem nonunit (e : ZMod g ≃+* U × (∀ i, S i)) {r : ℤ} (h : ¬IsUnit (r:ZMod g))
    (hu : IsUnit (r:U)) : ∃ i, (r:S i) = 0 := by
  by_contra! hne
  have hw : IsUnit (e (r:ZMod g)) := by
    rw [map_intCast,Prod.isUnit_iff]
    refine ⟨hu,isUnit_iff_exists_inv.mpr ⟨fun i => (r:S i)⁻¹,?_⟩⟩
    funext i
    exact mul_inv_cancel₀ (hne i)
  exact h (by simpa using hw.map e.symm)

omit [NeZero g] in
theorem local_eq {P : Type} [Field P] (φ : ZMod g →+* P)
    {a b : ℤ} (h : a ≡ b [ZMOD g]) : (a:P) = (b:P) := by
  have hd := congrArg φ ((ZMod.intCast_eq_intCast_iff ..).mpr h)
  simpa only [map_intCast] using hd

omit [NeZero g] in
theorem congruence_char {P : Type} [Field P] [DecidableEq P]
    (φ : ZMod g →+* P) (χ : Quad P) {c A D v h r s t : ℤ}
    (hc : c ≠ 0) (hb : IsCoprime B c)
    (eqn : A*B+c*D=q^2*v) (hs : c*s=q*v*h+A) (ht : c*t=q*r+B)
    (hi : h*r ≡ 1 [ZMOD (g:ℤ)*c]) :
    term χ q A B c D v (if (c:P)=0 then (t:P) else (r:P)⁻¹) =
      χ.val s * χ.val t := by
  have hb' : (c:P)=0 → (B:P)≠0 := by
    intro h₁ h₂
    obtain ⟨a,b,he⟩ := hb
    have he' := congrArg (fun z : ℤ => (z:P)) he
    simp [h₁,h₂] at he'
  have hi' := local_eq φ (hi.of_dvd (dvd_mul_right _ _))
  have hl := local_eq φ (lift_relation hc eqn hs ht hi)
  push_cast at hi' hl
  exact term_eq χ hb' hi' (by simpa using congrArg (fun z : ℤ => (z:P)) hs)
    (by simpa using congrArg (fun z : ℤ => (z:P)) ht) hl

omit [NeZero g] [NeZero C] in
theorem exist_lift {A D v r : ℤ}
    (hq : IsCoprime (C:ℤ) q)
    (eqn : A*B+(C:ℤ)*D=q^2*v) (ht : (C:ℤ) ∣ q*r+B)
    (hu : IsUnit (r:ZMod (g*C))) :
    ∃ h s : ℤ, h*r ≡ 1 [ZMOD (g:ℤ)*C] ∧ (C:ℤ)*s=q*v*h+A := by
  obtain ⟨h,n,he⟩ := isUnit_residue.mp hu
  rw [Nat.cast_mul] at he
  have hh : h*r ≡ 1 [ZMOD (g:ℤ)*C] :=
    Int.modEq_iff_dvd.mpr ⟨n,by linarith only [he]⟩
  obtain ⟨t,ht⟩ := ht
  obtain ⟨s,hs⟩ := first_congruence hq
    (show h*r=1+(C:ℤ)*(-n*g) by linarith only [he]) ht.symm eqn
  exact ⟨h,s,hh,hs.symm⟩


omit [NeZero C] in
theorem reduce_zero {P : Type} [Field P] {L : ℤ} (hb : IsCoprime L (C:ℤ))
    (h : (C:P) = 0) : (L:P) ≠ 0 := by
  intro hl
  obtain ⟨a,b,he⟩ := hb
  have he' := congrArg (fun z : ℤ => (z:P)) he
  simp [h,hl] at he'

variable [Fintype I] [∀ i, Fintype (S i)] [Fintype U]

omit [NeZero C] in
/-- Summation over the ordinary CRT ring equivalence, with one
dyadic factor d and the odd residue factors. -/
theorem product_sum (e : ZMod g ≃+* U × (∀ i, S i)) (u : ℂ) (d : U → ℂ)
    (χ : ∀ i, Quad (S i)) (hq : IsCoprime (C:ℤ) q)
    (A D v r t : ℤ) :
    (∑ z : ZMod g, u * d (e z).1 * ∏ i, term (χ i) q A B C D v
      (coord C q r t ((e z).2 i))) =
    u * (∑ x, d x) * ∏ i, (plain (χ i) q (A,B) (C,D) v + ramified (χ i) (A,B) (C,D) v) := by
  classical
  let f : ∀ i, S i → ℂ := fun i z => term (χ i) q A B C D v (coord C q r t z)
  have h : ∀ i, (∑ z, f i z) =
      plain (χ i) q (A,B) (C,D) v + ramified (χ i) (A,B) (C,D) v :=
    fun i => sum_term (χ i) q A B C D v r t (reduce_zero hq.symm)
  refine (Equiv.sum_comp e.toEquiv
    (fun w : U × (∀ i, S i) => u*d w.1 * ∏ i, f i (w.2 i))).trans ?_
  simp_rw [← h]
  rw [Fintype.sum_prod_type,Fintype.prod_sum,Finset.mul_sum _ _ u,Finset.sum_mul]
  apply sum_congr rfl
  intro x _
  rw [Finset.mul_sum]

/-- Factor the local h-sum over the fiber in (7.3). The inputs are
a CRT ring equivalence, vanishing on nonunits, and the pointwise
character factorization for *one* pair of integer quotients. -/
theorem separate_fiber (e : ZMod g ≃+* U × (∀ i, S i)) (χ : ∀ i, Quad (S i))
    (u : ℂ) (d : U → ℂ) (A D v t₀ : ℤ)
    (hq : IsCoprime (C:ℤ) q) (hb : IsCoprime B (C:ℤ))
    (eqn : A*B+(C:ℤ)*D=q^2*v) (hr : q*r₀+B=C*t₀)
    (K : Fiber g C q B → ℂ) [Fintype (Fiber g C q B)]
    (hz : ∀ r, ¬ IsUnit r.val → K r = 0)
    (hd : ∀ x : U, ¬ IsUnit ((r₀:U)+C*x) → d x = 0)
    (hk : ∀ z : ZMod g, ∀ h s : ℤ,
      h*(r₀+C*(z.val:ℤ)) ≡ 1 [ZMOD (g:ℤ)*C] →
      (C:ℤ)*s = q*v*h+A →
      K (parametrization g C q B r₀ ⟨t₀,hr⟩ z) =
        u * d (z.val:U) * ∏ i, (χ i).val s * (χ i).val (↑(t₀ + q*(z.val:ℤ)) : S i)) :
    (∑ r, K r) = u * (∑ x, d x) *
      ∏ i, (plain (χ i) q (A,B) (C,D) v + ramified (χ i) (A,B) (C,D) v) := by
  classical
  have hr' : (C:ℤ) ∣ q*r₀+B := ⟨t₀,hr⟩
  rw [← product_sum e u d χ hq A D v r₀ t₀]
  refine (Equiv.sum_comp (Equiv.ofBijective _ (inverse_fiber (g:=g) hq hr')) K).symm.trans ?_
  apply sum_congr rfl
  intro z _
  have hval : e z = ((z.val:U), fun i => (z.val:S i)) := by
    simpa only [ZMod.natCast_zmod_val] using map_natCast e z.val
  rw [hval]
  let r : ℤ := r₀+(C:ℤ)*z.val
  let t : ℤ := t₀+q*z.val
  have ht : (C:ℤ)*t = q*r+B := by unfold t r; linarith only [hr]
  have he (i : I) : term (χ i) q A B C D v (coord C q r₀ t₀ (z.val:S i)) =
      term (χ i) q A B C D v (if (C:S i) = 0 then (t:S i) else (r:S i)⁻¹) := by
    simp [coord,t,r]
  dsimp only
  simp_rw [he]
  by_cases hu : IsUnit (r : ZMod (g*C))
  · obtain ⟨h,s,hi,hs⟩ := exist_lift hq eqn ⟨t,ht.symm⟩ hu
    refine (hk z h s hi hs).trans ?_
    congr 1
    apply prod_congr rfl
    intro i _
    let φ := (Pi.evalRingHom S i).comp ((RingHom.snd U _).comp e.toRingHom)
    have hc : (C:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne C
    simpa only [Int.cast_natCast] using (congruence_char φ (χ i) hc hb eqn hs ht hi).symm
  · refine (hz _ hu).trans ?_
    by_cases hd' : IsUnit (r:U)
    · obtain ⟨i,hi⟩ := nonunit e (r:=r) (fun h => hu ((unit_lift ⟨t,ht.symm⟩ hb).mpr h)) hd'
      rw [prod_eq_zero (mem_univ i) ?_,mul_zero]
      rw [hi]
      apply term_zero (χ i) (reduce_zero hb)
      have hw := congrArg (fun a : ℤ => (a:S i)) ht
      simpa [hi] using hw
    · rw [hd _ (by simpa [r] using hd'),mul_zero,zero_mul]


/-- Arithmetic data for the power of two in q, and its part d in g. -/
structure Two (a d : ℕ) where
  χ : ZMod a →* ℂ
  quad : ∀ y, IsUnit y → χ y * χ y = 1
  bound : ∀ y, ‖χ y‖ ≤ 1
  small : a ≤ 8
  divides : d ∣ a

variable {a d : ℕ} [NeZero d] [NeZero a]

omit [NeZero a] in
/-- When d has smaller exponent than the conductor, a still divides
q₀ d. Thus q₀ times the lifted coordinate is well defined. -/
theorem times_lift (r : ℤ) (ha : (a:ℤ) ∣ q*d) :
    (q:ZMod a) * ((r:ZMod d).val:ZMod a) = (q:ZMod a) * (r:ZMod a) := by
  have hv : (((r:ZMod d).val:ℤ):ZMod d) = (r:ZMod d) := by simp
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp hv
  have h : ((q*((r:ZMod d).val:ℤ):ℤ):ZMod a) = ((q*r:ℤ):ZMod a) := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mpr
    rw [← mul_sub,hk,← mul_assoc]
    exact dvd_mul_of_dvd_left ha k
  simpa using h

open scoped Classical in
def Two.entry (T : Two a d) (q : ℤ) (y : ZMod d)
    (x w : ZMod a × ZMod a) (v : ZMod a) : ℂ :=
  if IsUnit w.1 then
    if IsUnit y then T.χ (((q:ZMod a)*(y⁻¹).val*v+x.1)*((q:ZMod a)*y.val+x.2)) else 0
  else T.χ ((y.val:ZMod a)*(w.2+x.1*y.val)*(w.1*y.val-x.2))

theorem Two.table (T : Two a d) (q : ℤ) :
    Split 4096 (fun x w v => ∑ y : ZMod d, T.entry q y x w v) := by
  apply dyadic _ _ _ (Two.entry T q)
  · intro i x j t
    unfold entry
    split_ifs
    exact T.bound _
    simp
    exact T.bound _
  · rw [ZMod.card]
    exact (Nat.le_of_dvd (NeZero.pos a) T.divides).trans T.small
  · rw [Fintype.card_prod,ZMod.card]
    exact Nat.mul_le_mul T.small T.small
  · rw [ZMod.card]; exact T.small

open scoped Classical in
def Two.key (a d : ℕ) (C : ℕ) (q r t : ℤ) (z : ZMod d) :=
  if IsUnit (C:ZMod a) then (r:ZMod d)+C*z else (t:ZMod d)+q*z

/-- Arithmetic consequences of d = gcd(g,2^ord₂(q)). The binary
branch is needed also when the exponent of 2 in g is strictly smaller. -/
structure Cases (a d g C : ℕ) (q B : ℤ) : Prop where
  dg : d ∣ g
  aq : (a:ℤ) ∣ q*d
  odd : IsUnit (C:ZMod a) → IsUnit (C:ZMod d)
  even : ¬ IsUnit (C:ZMod a) → d = a ∧ IsUnit (q:ZMod d) ∧
    (∀ y : ZMod d, IsUnit ((C:ZMod d)*y-B))

omit [NeZero g] [NeZero C] [NeZero d] [NeZero a] in
theorem key_bij (H : Cases a d g C q B) (r t : ℤ) :
    Function.Bijective (Two.key a d C q r t) := by
  unfold Two.key
  by_cases h : IsUnit (C:ZMod a)
  · simp only [h,if_true]
    exact lift_permutation _ _ (H.odd h)
  · simp only [h,if_false]
    exact lift_permutation _ _ (H.even h).2.1

omit [NeZero g] [NeZero C] in
theorem key_zero (T : Two a d) (H : Cases a d g C q B)
    (r t A D v : ℤ) (x : ZMod d) (hr : q*r+B=C*t)
    (h : ¬IsUnit ((r:ZMod d)+C*x)) :
    T.entry q (Two.key a d C q r t x) (A,B) (C,D) v = 0 := by
  by_cases hc : IsUnit (C:ZMod a)
  · simp [Two.entry,Two.key,hc,h]
  obtain ⟨_,hu,he⟩ := H.even hc
  have hm : (q:ZMod d)*(r:ZMod d)+B = C*(t:ZMod d) := by
    simpa using congrArg (fun w : ℤ => (w:ZMod d)) hr
  have hw := he (t+q*x)
  rw [show (C:ZMod d)*(t+q*x)-B=q*((r:ZMod d)+C*x) by
    linear_combination -hm] at hw
  exact (h (isUnit_of_mul_isUnit_right hw)).elim


open scoped Classical in
omit [NeZero g] in
theorem entry_value (T : Two a d) (H : Cases a d g C q B)
    {A D v r t h s : ℤ}
    (eqn : A*B+(C:ℤ)*D=q^2*v)
    (hs : (C:ℤ)*s=q*v*h+A) (ht : (C:ℤ)*t=q*r+B)
    (hi : h*r ≡ 1 [ZMOD (g:ℤ)*C]) :
    T.entry q (if IsUnit (C:ZMod a) then (r:ZMod d) else (t:ZMod d))
      (A,B) (C,D) v = T.χ s * T.χ t := by
  have hdg : (d:ℤ) ∣ (g:ℤ) := by exact_mod_cast H.dg
  have hr : (r:ZMod d)*(h:ZMod d) = 1 := by
    have hh := (ZMod.intCast_eq_intCast_iff _ _ d).mpr
      (hi.of_dvd (hdg.trans (dvd_mul_right _ _)))
    simpa [mul_comm] using hh
  have hr' : IsUnit (r:ZMod d) := isUnit_iff_exists_inv.mpr ⟨_,hr⟩
  by_cases hc : IsUnit (C:ZMod a)
  · simp only [Two.entry,hc,hr',if_true,ZMod.inv_eq_of_mul_eq_one _ _ _ hr,
      times_lift _ H.aq]
    have hs' : (q:ZMod a)*h*v+A = C*(s:ZMod a) := by
      simpa [mul_assoc,mul_comm,mul_left_comm] using congrArg (fun z : ℤ => (z:ZMod a)) hs.symm
    have ht' : (q:ZMod a)*r+B = C*(t:ZMod a) := by
      simpa using congrArg (fun z : ℤ => (z:ZMod a)) ht.symm
    rw [hs',ht',show (C:ZMod a)*s*(C*t)=(C:ZMod a)*C*(s*t) by ring,
      map_mul,map_mul,map_mul,T.quad _ hc,one_mul]
  · obtain ⟨rfl,_,he⟩ := H.even hc
    simp only [Two.entry,hc,if_false,ZMod.natCast_zmod_val]
    have hl := (ZMod.intCast_eq_intCast_iff _ _ d).mpr
      ((lift_relation (by exact_mod_cast NeZero.ne C) eqn hs ht hi).of_dvd hdg)
    push_cast at hl
    exact (dyadic_lift T.χ (T.quad _ (he _)) hl).symm


/-- The part of the odd character supported on primes outside g.
It is periodic modulo q₀. The conductor can be smaller than q₀. -/
structure Extra (q : ℤ) where
  χ : ℤ →* ℂ
  per : ∀ x y, x ≡ y [ZMOD q] → χ x = χ y
  sq : ∀ x, IsCoprime x q → χ x * χ x = 1
  bound : ∀ x, ‖χ x‖ ≤ 1

theorem Extra.cancel (E : Extra q) {c A s t j k : ℤ} (hc : IsCoprime c q)
    (hs : c*s=q*j+A) (ht : c*t=q*k+B) : E.χ s * E.χ t = E.χ A * E.χ B := by
  have ha := E.per A (c*s) (Int.modEq_iff_dvd.mpr ⟨j,by linarith only [hs]⟩)
  have hb := E.per B (c*t) (Int.modEq_iff_dvd.mpr ⟨k,by linarith only [ht]⟩)
  rw [ha,hb,← map_mul E.χ (c*s) (c*t), show c*s*(c*t)=c*c*(s*t) by ring, map_mul,map_mul,
    E.sq _ hc,one_mul,map_mul]

/-- Pointwise CRT decomposition of a character is a standard input.
The summation over lifts is proved below. -/
def CharacterProduct (ξ : ℤ → ℂ) (T : Two a d) (E : Extra q) (χ : ∀ i, Quad (S i)) : Prop :=
  ∀ m : ℤ, ξ m = E.χ m * T.χ m * ∏ i, (χ i).val m

/-- Equation (7.3) as a sum over the inverse residue r, identifying the
quotients by their defining equations. -/
def LocalTerm (ξ : ℤ → ℂ) (A v : ℤ) (K : Fiber g C q B → ℂ) : Prop :=
  (∀ j, ¬ IsUnit j.val → K j = 0) ∧
  ∀ (j : Fiber g C q B) (h r s t : ℤ), j.val = (r : ZMod (g*C)) →
    h*r ≡ 1 [ZMOD (g:ℤ)*C] → (C:ℤ)*s = q*v*h+A → (C:ℤ)*t = q*r+B →
    K j = ξ s * ξ t

set_option maxHeartbeats 800000 in
theorem factorization (e : ZMod g ≃+* ZMod d × (∀ i, S i))
    (T : Two a d) (E : Extra q) (χ : ∀ i, Quad (S i)) (ξ : ℤ → ℂ)
    (hχ : CharacterProduct ξ T E χ) (H : Cases a d g C q B)
    (A D v : ℤ) (hq : IsCoprime (C:ℤ) q) (hb : IsCoprime B (C:ℤ))
    (eqn : A*B+(C:ℤ)*D=q^2*v)
    (K : Fiber g C q B → ℂ) [Fintype (Fiber g C q B)] (hK : LocalTerm ξ A v K) :
    (∑ r, K r) = E.χ A * E.χ B * (∑ y, T.entry q y (A,B) (C,D) v) *
      ∏ i, (plain (χ i) q (A,B) (C,D) v + ramified (χ i) (A,B) (C,D) v) := by
  have hq' := hq
  obtain ⟨i,j,he⟩ := hq'
  let r₀ := -j*B
  let t₀ := i*B
  have hr : q*r₀+B=C*t₀ := by unfold r₀ t₀; linear_combination -B*he
  let f := fun y => T.entry q y (A,B) (C,D) v
  let δ := fun z => f (Two.key a d C q r₀ t₀ z)
  have hs : (∑ z, δ z) = ∑ y, T.entry q y (A,B) (C,D) v :=
    Equiv.sum_comp (Equiv.ofBijective _ (key_bij H r₀ t₀)) f
  rw [← hs]
  apply separate_fiber e χ _ δ A D v t₀ hq hb eqn hr K hK.1
  · exact fun x => key_zero T H r₀ t₀ A D v x hr
  · intro z h s hhr hcs
    let r : ℤ := r₀ + C*z.val
    let t : ℤ := t₀ + q*z.val
    have hct : (C:ℤ)*t = q*r+B := by unfold t r; linarith only [hr]
    have hd : δ (z.val:ZMod d) = T.χ s * T.χ t := by
      have ht := entry_value T H eqn hcs hct hhr
      refine Eq.trans ?_ ht
      unfold δ f Two.key r t
      by_cases hw : IsUnit (C:ZMod a) <;> simp [hw]
    have he' := E.cancel hq (show (C:ℤ)*s=q*(v*h)+A by linarith only [hcs]) hct
    rw [hK.2 _ h r s t rfl hhr hcs hct,hχ,hχ,hd,prod_mul_distrib]
    rw [← he']
    change _ = E.χ s * E.χ t * (T.χ s * T.χ t) *
      ((∏ i, (χ i).val (s:S i)) * ∏ i, (χ i).val (t:S i))
    ring


set_option maxHeartbeats 900000 in
/-- The separated extension of (7.3), uniform in all five variables.
The field sizes index the odd primes of g. The CRT ring equivalence
and character product are the standard local input. -/
theorem separation (P : Finset ℕ) (hp : ∀ p ∈ P, 1 ≤ p) (hg : (∏ p ∈ P, p) ≤ g)
    {Q : ℕ} (hQ : g ≤ Q)
    {R : (↥P) → Type} [∀ p, Field (R p)] [∀ p, DecidableEq (R p)] [∀ p, Fintype (R p)]
    (hc : ∀ p, Fintype.card (R p) = p.val)
    (e : ZMod g ≃+* ZMod d × (∀ p, R p))
    (T : Two a d) (E : Extra q) (χ : ∀ p, Quad (R p)) (ξ : ℤ → ℂ)
    (hχ : CharacterProduct ξ T E χ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (G : ℤ × ℤ → ℕ × ℤ → ℤ → ℂ), Split n G ∧
      (n:ℝ) ≤ (4096 * 4^⌈(4:ℝ)^ε⁻¹⌉₊) * g * (Q:ℝ)^ε ∧
    ∀ (A B : ℤ) (C : ℕ) [NeZero C] (D v : ℤ),
      IsCoprime (C:ℤ) q → IsCoprime B (C:ℤ) → A*B+(C:ℤ)*D=q^2*v →
      Cases a d g C q B → ∀ (K : Fiber g C q B → ℂ) [Fintype (Fiber g C q B)],
      LocalTerm ξ A v K → (∑ j, K j) = G (A,B) (C,D) v := by
  classical
  let H (p : ↥P) (x : ℤ × ℤ) (w : ℕ × ℤ) (v : ℤ) :=
    plain (χ p) q (x.1,x.2) (w.1,w.2) v + ramified (χ p) (x.1,x.2) (w.1,w.2) v
  let M (p : ℕ) := if h : p ∈ P then H ⟨p,h⟩ else fun _ _ _ => 0
  have hm : ∀ p ∈ P, Split (4*p) (M p) := by
    intro p h
    unfold M
    rw [dif_pos h]
    have hs := (odd_split (χ ⟨p,h⟩) q).pull
      (fun x : ℤ × ℤ => (x.1,x.2)) (fun w : ℕ × ℤ => (w.1,w.2)) (fun v : ℤ => v)
    rw [hc] at hs
    exact hs
  let u (x : ℤ × ℤ) := E.χ x.1 * E.χ x.2
  have hu : ∀ x, ‖u x‖ ≤ 1 := fun x => unit_product (E.bound _) (E.bound _)
  have hD := (T.table q).pull (fun x : ℤ × ℤ => (x.1,x.2))
    (fun w : ℕ × ℤ => (w.1,w.2)) (fun v : ℤ => v)
  obtain ⟨n,hG,hn⟩ := assemble P hp hg hQ u hu _ hD M hm hε
  refine ⟨n,_,hG,hn,?_⟩
  intro A B C _ D v hq hb he hd K _ hK
  dsimp only
  rw [factorization e T E χ ξ hχ hd A D v hq hb he K hK,
    ← prod_attach P (fun p => M p (A,B) (C,D) v)]
  congr 1
  apply prod_congr rfl
  intro p _
  simp only [M,dif_pos p.property,H]


omit [NeZero g] in
/-- The integrand on the inverse fiber exists and is independent
of the chosen integer representatives. -/
theorem localTerm_exists (ξ : ℤ → ℂ)
    (per : ∀ x y, x ≡ y [ZMOD (g:ℤ)*q] → ξ x = ξ y)
    (A D v : ℤ) (hq : IsCoprime (C:ℤ) q)
    (eqn : A*B+(C:ℤ)*D=q^2*v) :
    ∃ K : Fiber g C q B → ℂ, LocalTerm ξ A v K := by
  classical
  have hc : (C:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne C
  have hx (j : Fiber g C q B) : ∃ w : ℂ, (¬ IsUnit j.val → w = 0) ∧
      ∀ h r s t : ℤ, j.val = (r : ZMod (g*C)) →
        h*r ≡ 1 [ZMOD (g:ℤ)*C] → (C:ℤ)*s = q*v*h+A → (C:ℤ)*t = q*r+B →
        w = ξ s * ξ t := by
    by_cases hu : IsUnit j.val
    · obtain ⟨r,hr,ht⟩ := j.property
      obtain ⟨h,s,hi,hs⟩ := exist_lift hq eqn ht (by rwa [hr])
      obtain ⟨t,ht⟩ := ht
      refine ⟨ξ s * ξ t,fun h => (h hu).elim, ?_⟩
      intro h' r' s' t' hr' hi' hs' ht'
      obtain ⟨m,hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp (hr.trans hr')
      rw [Nat.cast_mul] at hm
      obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hi
      obtain ⟨l,hl⟩ := Int.modEq_iff_dvd.mp hi'
      have hi'' : h'-h = (g:ℤ)*C*(h'*k-h*l-h*h'*m) := by
        linear_combination h'*hk - h*hl - h*h'*hm
      have es := per s s' (Int.modEq_iff_dvd.mpr
        ⟨v*(h'*k-h*l-h*h'*m), by
          apply mul_left_cancel₀ hc
          linear_combination hs' - hs + q*v*hi''⟩)
      have et := per t t' (Int.modEq_iff_dvd.mpr
        ⟨m, by
          apply mul_left_cancel₀ hc
          linear_combination ht' + ht + q*hm⟩)
      rw [es,et]
    · refine ⟨0,fun _ => rfl,?_⟩
      intro h r s t hr hi _ _
      exfalso
      apply hu
      rw [hr,isUnit_iff_exists_inv']
      refine ⟨(h:ZMod (g*C)),?_⟩
      have h' : h*r ≡ 1 [ZMOD ((g*C:ℕ):ℤ)] := by simpa using hi
      simpa using (ZMod.intCast_eq_intCast_iff ..).mpr h'
  choose K hK using hx
  exact ⟨K,fun j => (hK j).1,fun j => (hK j).2⟩

end QuadraticTwists.Separation.CRT
