import QuadraticTwists.Poisson
import QuadraticTwists.Lattice

/-!
# Fixed common period in §9

Use Bezout representatives r = C z − j B, t = q z + i B, where
i C + j q = 1. A change of C by a multiple of Q admits coefficients
congruent to i,j modulo Q. This avoids prime-power case splits.
-/
open Finset
noncomputable section
namespace QuadraticTwists.CommonPeriod
open Poisson Separation Separation.CRT
variable {g C : ℕ} [NeZero g] [NeZero C] {q A B L v : ℤ}
variable {Q : ℕ} {D E : Primitive}

def Bval (i : Period Q D) (s : ℤ) :=
  if (i.copies:ℤ) ∣ s then D.τ / D.q * D.χ (s/i.copies) else 0

omit [NeZero g] in
theorem periodic (i : Period Q D) (hQ : (Q:ℤ)=g*q) (x y : ℤ)
    (h : x ≡ y [ZMOD (g:ℤ)*q]) : Bval i x = Bval i y := by
  have hp : (i.copies:ℤ) ≠ 0 := by exact_mod_cast i.pos.ne'
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h
  have he : y = x+i.copies*((D.q:ℤ)*k) := by
    have ho : (i.copies:ℤ)*D.q = g*q := by
      rw [← hQ]; exact_mod_cast i.exact_period.symm
    rw [← mul_assoc,ho]
    linarith only [hk]
  unfold Bval
  rw [he,Int.add_mul_ediv_left _ _ hp,D.per]
  simp only [dvd_add_left (dvd_mul_right _ _)]

theorem factor (i : Period Q D) (s : ℤ) :
    D.complete (i.copies*C) (C*s) = Bval i s := by
  have hi := i.pos
  have hc := NeZero.pos C
  by_cases hd : (i.copies:ℤ) ∣ s
  · obtain ⟨k,hk⟩ := hd
    rw [D.quotient additive (by positivity : 0 < i.copies*C)
      (show (C:ℤ)*s=((i.copies*C:ℕ):ℤ)*k by rw [hk,Nat.cast_mul];ring),Bval,hk,
      if_pos (dvd_mul_right _ _),Int.mul_ediv_cancel_left _ (by positivity : (i.copies:ℤ) ≠ 0)]
  · have hm : ¬ ((i.copies*C:ℕ):ℤ) ∣ (C:ℤ)*s := by
      rw [Nat.cast_mul,mul_comm]
      exact fun hh => hd (Int.dvd_of_mul_dvd_mul_left (by positivity) hh)
    rw [D.evaluation additive (by positivity),if_neg hm,Bval,if_neg hd]

def MixedTerm (X Y : ℤ → ℂ) (A v : ℤ) (K : Fiber g C q B → ℂ) : Prop :=
  (∀ j, ¬ IsUnit j.val → K j = 0) ∧
  ∀ (j : Fiber g C q B) (h r s t : ℤ), j.val = (r : ZMod (g*C)) →
    h*r ≡ 1 [ZMOD (g:ℤ)*C] → (C:ℤ)*s = q*v*h+A → (C:ℤ)*t = q*r+B →
    K j = X s * Y t


omit [NeZero g] in
theorem mixed_exists (X Y : ℤ → ℂ)
    (per : ∀ x y, x ≡ y [ZMOD (g:ℤ)*q] → X x = X y)
    (perY : ∀ x y, x ≡ y [ZMOD (g:ℤ)*q] → Y x = Y y)
    (A D v : ℤ) (hq : IsCoprime (C:ℤ) q)
    (eqn : A*B+(C:ℤ)*D=q^2*v) :
    ∃ K : Fiber g C q B → ℂ, MixedTerm X Y A v K := by
  classical
  have hc : (C:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne C
  have hx (j : Fiber g C q B) : ∃ w : ℂ, (¬ IsUnit j.val → w = 0) ∧
      ∀ h r s t : ℤ, j.val = (r : ZMod (g*C)) →
        h*r ≡ 1 [ZMOD (g:ℤ)*C] → (C:ℤ)*s = q*v*h+A → (C:ℤ)*t = q*r+B →
        w = X s * Y t := by
    by_cases hu : IsUnit j.val
    · obtain ⟨r,hr,ht⟩ := j.property
      obtain ⟨h,s,hi,hs⟩ := exist_lift hq eqn ht (by rwa [hr])
      obtain ⟨t,ht⟩ := ht
      refine ⟨X s * Y t,fun h => (h hu).elim, ?_⟩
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
      have et := perY t t' (Int.modEq_iff_dvd.mpr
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


set_option maxHeartbeats 600000 in
theorem mixed_to_fiber (i : Period Q D) (j : Period Q E) (hQ : (Q:ℤ) = g*q) (hq : IsCoprime (C:ℤ) q)
    (he : A*B+C*L=q^2*v) [Fintype (Fiber g C q B)]
    (K : Fiber g C q B → ℂ) (hK : MixedTerm (Bval i) (Bval j) A v K) :
    ((g*C:ℕ):ℂ) * Q * P (g*C) i j v (g*A) (g*B)
      = (Q:ℂ) * ∑ r, K r := by
  classical
  let S := univ.filter fun h : (ZMod (g*C))ˣ => (C:ℤ) ∣ q*rep h⁻¹+B
  let T := univ.filter fun j : Fiber g C q B => IsUnit j.val
  let f := fun h : (ZMod (g*C))ˣ => summand i j v (g*A) (g*B) h
  have h₁ : ∑ h ∈ S, f h = ∑ h, f h := by
    apply sum_filter_of_ne
    intro h _ hf
    have hh := (congruences additive i j h hf).2
    rw [hQ,Nat.cast_mul,mul_assoc,← mul_add] at hh
    exact Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast NeZero.ne g) hh
  have h₂ : ∑ j ∈ T, K j = ∑ j, K j := by
    apply sum_filter_of_ne
    intro j _ hj
    exact of_not_not (fun hn => hj (hK.1 j hn))
  let e : ∀ h ∈ S, Fiber g C q B :=
    fun h hh => ⟨(h⁻¹).val,rep h⁻¹,rep_cast _,(mem_filter.mp hh).2⟩
  have hn : ((g*C:ℕ):ℂ) ≠ 0 := by exact_mod_cast NeZero.ne (g*C)
  unfold P
  rw [mul_comm ((g*C:ℕ):ℂ),mul_assoc,mul_div_cancel₀ _ hn,← h₂,← h₁,mul_sum,mul_sum]
  apply sum_bij e
  · intro h hh
    exact mem_filter.mpr ⟨mem_univ _,(h⁻¹).isUnit⟩
  · intro h hh j hj he'
    apply inv_injective
    apply Units.ext
    exact congrArg Subtype.val he'
  · intro j hj
    let h := (mem_filter.mp hj).2.unit⁻¹
    have hv : (h⁻¹).val = j.val := by simp [h]
    have hh : h ∈ S := mem_filter.mpr ⟨mem_univ _,fiber_dvd j ((rep_cast _).trans hv)⟩
    exact ⟨h,hh,Subtype.ext hv⟩
  · intro h hh
    obtain ⟨s,t,hs,ht⟩ := quotient_pair hq he h (mem_filter.mp hh).2
    have hi := inverse h
    rw [Nat.cast_mul] at hi
    rw [hK.2 (e h hh) _ _ s t (rep_cast h⁻¹).symm hi hs ht]
    have hx : (Q:ℤ)*v*rep h+g*A = ((g*C:ℕ):ℤ)*s := by
      rw [hQ,Nat.cast_mul]; linear_combination -(g:ℤ)*hs
    have hy : (Q:ℤ)*rep h⁻¹+g*B = ((g*C:ℕ):ℤ)*t := by
      rw [hQ,Nat.cast_mul]; linear_combination -(g:ℤ)*ht
    unfold f summand
    rw [hx,hy,factor,factor]



/-- Choose Bezout coefficients at C' compatible with those at C. -/
theorem compatible {M c c' i j : ℤ}
    (hb : i*c+j*q=1) (hq' : IsCoprime c' q) (hc : c ≡ c' [ZMOD M]) :
    ∃ i' j' : ℤ, i'*c'+j'*q=1 ∧ i ≡ i' [ZMOD M] ∧ j ≡ j' [ZMOD M] := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hc
  obtain ⟨a,b,he⟩ := hq'
  refine ⟨i-M*k*i*a,j-M*k*i*b,?_,Int.modEq_iff_dvd.mpr ⟨-k*i*a,by ring⟩,
    Int.modEq_iff_dvd.mpr ⟨-k*i*b,by ring⟩⟩
  linear_combination hb+i*hk-M*k*i*he

theorem combine {c d s t M : ℤ} (h : IsCoprime c d)
    (hc : c*s ≡ c*t [ZMOD M]) (hd : d*s ≡ d*t [ZMOD M]) :
    s ≡ t [ZMOD M] := by
  obtain ⟨i,j,he⟩ := h
  have hh := (hc.mul_left i).add (hd.mul_left j)
  rwa [← mul_assoc,← mul_assoc j,← add_mul,he,one_mul,
      ← mul_assoc,← mul_assoc j,← add_mul,he,one_mul] at hh

omit [NeZero g] in
/-- Recover the first quotient modulo gq without dividing by C
at ramified primes. Use C*s and (q²r)*s, whose multipliers are coprime. -/
theorem first_mod {c c' h h' s s' t t' r r' A' L' v' : ℤ}
    (hq : IsCoprime c q) (hcr : IsCoprime c r)
    (hc : c ≡ c' [ZMOD (g:ℤ)*q]) (hr : r ≡ r' [ZMOD (g:ℤ)*q])
    (ht : t ≡ t' [ZMOD (g:ℤ)*q]) (ha : A ≡ A' [ZMOD (g:ℤ)*q])
    (hl : L ≡ L' [ZMOD (g:ℤ)*q]) (hv : v ≡ v' [ZMOD (g:ℤ)*q])
    (hi : h*r ≡ 1 [ZMOD g]) (hi' : h'*r' ≡ 1 [ZMOD g])
    (hs : c*s=q*v*h+A) (hs' : c'*s'=q*v'*h'+A')
    (hu : s*(q*r) ≡ L+A*t [ZMOD g]) (hu' : s'*(q*r') ≡ L'+A'*t' [ZMOD g]) :
    s ≡ s' [ZMOD (g:ℤ)*q] := by
  have hd : (g:ℤ) ∣ g*q := dvd_mul_right _ _
  have hh : h ≡ h' [ZMOD g] := by
    have h₁ := (hi'.symm.mul_left h).trans
      (show h*(h'*r') ≡ h'*(h*r) [ZMOD g] from by
        rw [mul_left_comm]; exact ((hr.of_dvd hd).symm.mul_left h).mul_left h')
    simpa using h₁.trans (hi.mul_left h')
  apply combine ((hq.pow_right (n:=2)).mul_right hcr)
  · have h₁ := ((hh.mul_right'.trans (Int.ModEq.refl (h'*q))).mul_right v)
    have h₂ := ((hv.mul_left (h'*q)))
    apply Int.ModEq.trans _ (hc.symm.mul_right s')
    rw [hs,hs',show q*v*h=h*q*v by ring,show q*v'*h'=h'*q*v' by ring]
    exact (h₁.trans h₂).add ha
  · have h₁ := (hu.trans ((hl.add (ha.mul ht)).of_dvd hd)).trans hu'.symm
    have h₂ : s*(q*r)*q ≡ s'*(q*r')*q [ZMOD (g:ℤ)*q] := h₁.mul_right'
    apply Int.ModEq.trans _ ((hr.symm.mul_left (q^2)).mul_right s')
    convert h₂ using 1 <;> ring


structure Datum (q : ℤ) where
  A : ℤ
  B : ℤ
  C : ℕ
  L : ℤ
  v : ℤ
  nz : NeZero C
  hq : IsCoprime (C:ℤ) q
  hb : IsCoprime B (C:ℤ)
  he : A*B+(C:ℤ)*L=q^2*v

attribute [local instance] Datum.nz

namespace Datum
variable (x : Datum q)

def coeff (g : ℕ) [NeZero g] (i : Period Q D) (j : Period Q E) :=
  ((g*x.C:ℕ):ℂ) * Q * P (g*x.C) i j x.v (g*x.A) (g*x.B)

def r (j z : ℤ) := -j*x.B+x.C*z
def t (i z : ℤ) := i*x.B+q*z

theorem inv_cond (i j z : ℤ) (h : i*x.C+j*q=1) :
    (x.C:ℤ)*x.t i z = q*x.r j z+x.B := by
  unfold t r
  linear_combination x.B*h

omit [NeZero g] in
theorem lift_ex {r₁ t₁ : ℤ} (ht : (x.C:ℤ)*t₁=q*r₁+x.B)
    (hu : IsUnit (r₁ : ZMod g)) :
    ∃ h s : ℤ, h*r₁ ≡ 1 [ZMOD (g:ℤ)*x.C] ∧ (x.C:ℤ)*s=q*x.v*h+x.A ∧
        s*(q*r₁) ≡ x.L+x.A*t₁ [ZMOD g] := by
  have hw : (x.C:ℤ) ∣ q*r₁+x.B := ⟨t₁,ht.symm⟩
  obtain ⟨h,s,hi,hs⟩ := exist_lift x.hq x.he hw ((unit_lift hw x.hb).mpr hu)
  have hc : (x.C:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne x.C
  have hl := lift_relation hc x.he hs ht hi
  rw [ht,add_sub_cancel_right] at hl
  exact ⟨h,s,hi,hs,hl⟩

def index (i j : ℤ) (h : i*x.C+j*q=1) : ZMod g ≃ Fiber g x.C q x.B :=
  Equiv.ofBijective _ (inverse_fiber (g:=g) x.hq
    (show (x.C:ℤ) ∣ q*(-j*x.B)+x.B from
      ⟨i*x.B,by linear_combination -x.B*h⟩))

theorem index_val (i j : ℤ) (h : i*x.C+j*q=1) (z : ZMod g) :
    (x.index i j h z).val = (x.r j z.val:ZMod (g*x.C)) := rfl

theorem fail {X Y : ℤ → ℂ} (K : Fiber g x.C q x.B → ℂ) (hk : MixedTerm X Y x.A x.v K)
    (i j : ℤ) (h : i*x.C+j*q=1) (z : ZMod g) (hn : ¬IsUnit (x.r j z.val:ZMod g)) :
    K (x.index i j h z) = 0 := by
  apply hk.1
  rw [index_val,unit_lift (show (x.C:ℤ) ∣ q*x.r j z.val + x.B from
    ⟨_,(x.inv_cond i j z.val h).symm⟩) x.hb]
  exact hn

theorem expansion (i : Period Q D) (j : Period Q E) (hQ : (Q:ℤ) = g*q) (a b : ℤ)
    (he : a*x.C+b*q=1) :
    ∃ K : Fiber g x.C q x.B → ℂ, MixedTerm (Bval i) (Bval j) x.A x.v K ∧
      x.coeff g i j = (Q:ℂ) * ∑ z : ZMod g, K (x.index a b he z) := by
  classical
  letI : Fintype (Fiber g x.C q x.B) := by unfold Fiber; infer_instance
  obtain ⟨K,hK⟩ := mixed_exists _ _ (periodic i hQ) (periodic j hQ) x.A x.L x.v x.hq x.he
  refine ⟨K,hK,?_⟩
  rw [Equiv.sum_comp]
  exact mixed_to_fiber i j hQ x.hq x.he K hK

set_option maxHeartbeats 900000 in
theorem congruent (y : Datum q) (i : Period Q D) (j : Period Q E) (hQ : (Q:ℤ) = g*q)
    (ha : x.A ≡ y.A [ZMOD (g:ℤ)*q]) (hb : x.B ≡ y.B [ZMOD (g:ℤ)*q])
    (hc : (x.C:ℤ) ≡ (y.C:ℤ) [ZMOD (g:ℤ)*q]) (hl : x.L ≡ y.L [ZMOD (g:ℤ)*q])
    (hv : x.v ≡ y.v [ZMOD (g:ℤ)*q]) : x.coeff g i j = y.coeff g i j := by
  obtain ⟨m,n,h⟩ := x.hq
  obtain ⟨m',n',h',hm,hn⟩ := compatible h y.hq hc
  obtain ⟨K,hK,hx⟩ := x.expansion i j hQ m n h
  obtain ⟨M,hM,hy⟩ := y.expansion i j hQ m' n' h'
  rw [hx,hy]
  congr 1
  apply sum_congr rfl
  intro z _
  have hr : x.r n z.val ≡ y.r n' z.val [ZMOD (g:ℤ)*q] :=
    (hn.neg.mul hb).add (hc.mul_right _)
  have ht : x.t m z.val ≡ y.t m' z.val [ZMOD (g:ℤ)*q] :=
    (hm.mul hb).add_right _
  have hr' := (ZMod.intCast_eq_intCast_iff _ _ g).mpr (hr.of_dvd (dvd_mul_right _ _))
  by_cases hu : IsUnit (x.r n z.val:ZMod g)
  · have hu' : IsUnit (y.r n' z.val:ZMod g) := hr' ▸ hu
    have tx := x.inv_cond m n z.val h
    have ty := y.inv_cond m' n' z.val h'
    obtain ⟨H,s,hi,hs,hL⟩ := x.lift_ex tx hu
    obtain ⟨H',s',hi',hs',hL'⟩ := y.lift_ex ty hu'
    have hcr : IsCoprime (x.C:ℤ) (x.r n z.val) := by
      have hw := x.hb.add_mul_right_left (-x.t m z.val)
      rw [show x.B + -x.t m z.val*x.C=(-q)*x.r n z.val by linarith only [tx]] at hw
      exact hw.of_mul_left_right.symm
    have hsmod := first_mod x.hq hcr hc hr ht ha hl hv
      (hi.of_dvd (dvd_mul_right _ _)) (hi'.of_dvd (dvd_mul_right _ _)) hs hs' hL hL'
    rw [hK.2 _ H _ s _ (x.index_val _ _ _ _) hi hs tx,
      hM.2 _ H' _ s' _ (y.index_val _ _ _ _) hi' hs' ty,
      periodic i hQ _ _ hsmod,periodic j hQ _ _ ht]
  · have hu' : ¬IsUnit (y.r n' z.val:ZMod g) := hr' ▸ hu
    rw [x.fail _ hK _ _ h z hu,y.fail _ hM _ _ h' z hu']


theorem coefficient_bound [NeZero Q] (i : Period Q D) (j : Period Q E) :
    ‖x.coeff g i j‖ ≤ (Q:ℝ)^2 := by
  have hp : 1 ≤ (D.q:ℝ) := by exact_mod_cast D.pos
  have he : 1 ≤ (E.q:ℝ) := by exact_mod_cast E.pos
  have hs : 1 ≤ Real.sqrt ((D.q:ℝ)*E.q) := Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hp he)
  have hg := Nat.le_of_dvd (NeZero.pos Q) (Nat.gcd_dvd_right (g*x.C) Q)
  refine (weighted_bound (c:=g*x.C) additive i j x.v (g*x.A) (g*x.B)).trans ?_
  rw [sq]
  exact mul_le_mul (div_le_self (by positivity) hs) (by exact_mod_cast hg)
    (by positivity) (by positivity)

abbrev Codes (Q : ℕ) := (ZMod Q × ZMod Q) × (ZMod Q × ZMod Q) × ZMod Q
def code (Q : ℕ) : Codes Q := ((x.A,x.B),(x.C,x.L),x.v)

theorem code_congr (y : Datum q) (i : Period Q D) (j : Period Q E)
    (hQ : (Q:ℤ) = g*q) (h : x.code Q = y.code Q) :
    x.coeff g i j = y.coeff g i j := by
  have cv {a b : ℤ} (h : (a:ZMod Q) = (b:ZMod Q)) : a ≡ b [ZMOD (g:ℤ)*q] :=
    hQ ▸ (ZMod.intCast_eq_intCast_iff ..).mp h
  simp only [code,Prod.mk.injEq] at h
  exact congruent x y i j hQ (cv h.1.1) (cv h.1.2)
    (cv (by simpa using h.2.1.1)) (cv h.2.1.2) (cv h.2.2)

/-- Uniform separation at a fixed common period. The amplitude factor is
Q² and the number of terms is at most Q³. The function is defined beyond
the coprime domain. -/
theorem separated [NeZero Q] (i : Period Q D) (j : Period Q E) (hQ : (Q:ℤ) = g*q) :
    ∃ G : ℤ × ℤ → ℕ × ℤ → ℤ → ℂ, Split (Q^3) G ∧
      ∀ y : Datum q, y.coeff g i j = (Q:ℂ)^2 * G (y.A,y.B) (y.C,y.L) y.v := by
  classical
  let f := fun w : Codes Q => if h : ∃ t : Datum q, t.code Q = w
    then h.choose.coeff g i j / (Q:ℂ)^2 else 0
  have hn : (Q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  have hp := NeZero.pos Q
  have hfn (w : Codes Q) : ‖f w‖ ≤ 1 := by
    unfold f
    split
    · rw [norm_div,norm_pow,Complex.norm_natCast,div_le_iff₀ (by positivity),one_mul]
      exact coefficient_bound _ _ _
    · simp
  let G := fun (a : ℤ × ℤ) (b : ℕ × ℤ) (z : ℤ) =>
    f ((a.1,a.2),(b.1,b.2),z)
  refine ⟨G,?_,?_⟩
  · refine ⟨(ZMod Q × ZMod Q) × ZMod Q, inferInstance, fun p a => f ((a.1,a.2),p),
      fun p b => if p.1 = ((b.1:ZMod Q),(b.2:ZMod Q)) then 1 else 0,
      fun p z => if p.2 = z then 1 else 0, ?_,fun _ _ => hfn _,?_,?_,?_⟩
    · simp only [Fintype.card_prod,ZMod.card]
      exact le_of_eq (by ring)
    · intro p b
      dsimp only
      split <;> simp
    · intro p z
      dsimp only
      split <;> simp
    · intro a b z
      rw [Fintype.sum_prod_type]
      simp [G,mul_ite]
  · intro y
    change y.coeff g i j = (Q:ℂ)^2 * f (y.code Q)
    have hy : ∃ t : Datum q, t.code Q = y.code Q := ⟨y,rfl⟩
    rw [show f (y.code Q) = hy.choose.coeff g i j / (Q:ℂ)^2 by unfold f; rw [dif_pos hy],
      hy.choose.code_congr y i j hQ hy.choose_spec,mul_div_cancel₀ _ (pow_ne_zero _ hn)]

end Datum


open Lattice Real

/-- Functions of x, y and x+y may sum over different finite sets
of factorizations. Encode each normalized sum as a linear functional. -/
abbrev Test (X : Type) := ℤ → (X → ℂ) →ₗ[ℂ] ℂ
def Admissible {X : Type} (F : Test X) :=
  ∀ (f : X → ℂ), (∀ x, ‖f x‖ ≤ 1) → Lattice.bounded (fun n => F n f)

theorem finite_test {X J : Type} (s : ℤ → Finset J) (w : ℤ → J → ℂ) (u : ℤ → J → X)
    (hw : ∀ n, ∑ j ∈ s n, ‖w n j‖ ≤ 1) :
    ∃ F : Test X, Admissible F ∧ ∀ n f, F n f = ∑ j ∈ s n, w n j * f (u n j) := by
  let F : Test X := fun n => ∑ j ∈ s n, w n j • LinearMap.proj (R:=ℂ) (φ:=fun _ : X => ℂ) (u n j)
  have hf (n : ℤ) (f : X → ℂ) : F n f = ∑ j ∈ s n, w n j * f (u n j) := by
    simp [F,LinearMap.sum_apply]
  refine ⟨F,?_,hf⟩
  intro f h n
  dsimp only
  rw [hf]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (hw n)
  apply sum_le_sum
  intro j _
  rw [norm_mul]
  exact mul_le_of_le_one_right (by positivity) (h _)

abbrev Kernel := ℤ × ℤ → ℕ × ℤ → ℤ → ℂ

def boxSum (s : Finset Pt) (N : ℤ) (M : ℝ) (F : Test (ℤ × ℤ)) (G : Test (ℕ × ℤ))
    (H : Test ℤ) (L : Kernel) :=
  ∑ p ∈ s, (F p.1 (fun a => G (Y N p) (fun b => H (N*p.2) (L a b)))) *
      Lattice.e (phaseAt N M p) / ((((p.1:ℝ)*Y N p)^(1/4:ℝ):ℝ):ℂ)

set_option maxHeartbeats 600000 in
/-- Weighted lattice estimate with a separated arithmetic kernel and
arbitrary contractive tests on the three integer coordinates. -/
theorem split_box {s : Finset Pt} {N : ℤ} {K U V Δ C₀ M : ℝ}
    (h : Lattice.Data s N K U V Δ) (vd : Differencing) (cf : FirstDerivative C₀)
    (hc : 1 ≤ C₀) (hv : V ≤ K^(2/3:ℝ)*(N:ℝ)^(1/3:ℝ))
    (hs : M = K ∨ M = 2-K)
    {F : Test (ℤ × ℤ)} {G : Test (ℕ × ℤ)} {H : Test ℤ}
    (hf : Admissible F) (hg : Admissible G) (hh : Admissible H)
    {L : Kernel} {n : ℕ} (hl : Split n L) :
    ‖boxSum s N M F G H L‖ ≤
      n * (240*C₀ * K^(1/6:ℝ) * (N:ℝ)^(-(2/3):ℝ) * (U*V)^(1/2:ℝ) * √(log (2*U))) := by
  obtain ⟨I,fi,u,w,r,hI,hu,hw,hr,hL⟩ := hl
  let A := fun i x => F x (u i)
  let B := fun i y => G y (w i)
  let R := fun i z => H z (r i)
  have h₁ (x y z : ℤ) :
      F x (fun a => G y (fun b => H z (L a b))) = ∑ i, A i x * B i y * R i z := by
    have h₂ (a b) : L a b = ∑ i, (u i a * w i b) • r i := by
      ext t
      simp [Finset.sum_apply, hL]
    have h₃ (a) : (fun b => H z (L a b)) = ∑ i, (u i a * R i z) • w i := by
      funext b
      rw [h₂]
      simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      apply sum_congr rfl
      intro i _
      unfold R
      ring
    have h₄ : (fun a => G y (fun b => H z (L a b))) = ∑ i, (B i y * R i z) • u i := by
      funext a
      rw [h₃]
      simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      apply sum_congr rfl
      intro i _
      unfold B
      ring
    rw [h₄]
    simp only [map_sum,map_smul,smul_eq_mul]
    apply sum_congr rfl
    intro i _
    unfold A
    ring
  have he : boxSum s N M F G H L = ∑ i, W s N M (A i) (B i) (R i) := by
    unfold boxSum W
    rw [sum_comm (s:=univ) (t:=s)]
    apply sum_congr rfl
    intro p _
    rw [h₁,Finset.sum_mul,Finset.sum_div]
    apply sum_congr rfl
    intro i _
    unfold Cw Lattice.plain
    ring
  rw [he]
  let b := 240*C₀ * K^(1/6:ℝ) * (N:ℝ)^(-(2/3):ℝ) * (U*V)^(1/2:ℝ) * √(log (2*U))
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _i : I, b)
  · exact sum_le_sum (fun i _ =>
      (Lattice.trilinear h vd cf hc hv (hf _ (hu i)) (hg _ (hw i)) (hh _ (hr i)) hs).2)
  · rw [sum_const,card_univ,nsmul_eq_mul]
    have hN := h.q
    have hK := h.k
    have hU := h.u
    have hV : 1 ≤ V := hU.trans h.v
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hI) (by unfold b; positivity)


/-- One extension of the Poisson kernel works for all boxes and
all normalized divisor sums at the fixed pair of conductors. -/
theorem period_box [NeZero Q] (i : Period Q D) (j : Period Q E) (hQ : (Q:ℤ) = g*q) :
    ∃ L : Kernel, (∀ x : Datum q,
      x.coeff g i j = (Q:ℂ)^2 * L (x.A,x.B) (x.C,x.L) x.v) ∧
    ∀ {s : Finset Pt} {N : ℤ} {K U V Δ C₀ M : ℝ},
      Lattice.Data s N K U V Δ → Differencing → FirstDerivative C₀ →
      1 ≤ C₀ → V ≤ K^(2/3:ℝ)*(N:ℝ)^(1/3:ℝ) → (M = K ∨ M = 2-K) →
    ∀ {F : Test (ℤ × ℤ)} {G : Test (ℕ × ℤ)} {H : Test ℤ},
      Admissible F → Admissible G → Admissible H →
      ‖(Q:ℂ)^2 * boxSum s N M F G H L‖ ≤
        (Q:ℝ)^5 * (240*C₀ * K^(1/6:ℝ) * (N:ℝ)^(-(2/3):ℝ) * (U*V)^(1/2:ℝ) * √(log (2*U))) := by
  obtain ⟨L,hl,hx⟩ := Datum.separated i j hQ
  refine ⟨L,hx,?_⟩
  intro s N K U V Δ C₀ M h vd cf hc hv hs F G H hf hg hh
  rw [norm_mul,norm_pow,Complex.norm_natCast]
  have ht := split_box h vd cf hc hv hs hf hg hh hl
  rw [Nat.cast_pow] at ht
  apply (mul_le_mul_of_nonneg_left ht (sq_nonneg (Q:ℝ))).trans
  exact le_of_eq (by ring)


/-- Normalize an input sequence on the sum coordinate by extracting
√(N/V). The zero extension below V provides a global unit bound. -/
def radial (V : ℝ) (β : ℤ → ℂ) (z : ℤ) :=
  if V ≤ (z:ℝ) then β z * (↑(√(V/(z:ℝ))) : ℂ) else 0

theorem radial_bound {V : ℝ} (hv : 0 < V) {β : ℤ → ℂ} (hb : Lattice.bounded β) :
    Lattice.bounded (radial V β) := by
  intro z
  unfold radial
  split
  · rename_i hz
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_one₀ (hb _) (sqrt_nonneg _) (by
      simpa using Real.sqrt_le_sqrt ((div_le_one (hv.trans_le hz)).mpr hz))
  · simp

theorem radial_exact {N : ℤ} {V : ℝ} (hn : 0 < (N:ℝ)) (hv : 0 < V)
    (β : ℤ → ℂ) (p : Pt) (hx : 0 ≤ (p.1:ℝ)) (hy : V ≤ (Y N p:ℝ)) :
    (↑(√((N:ℝ)/V)) : ℂ) * radial V β (N*p.2) =
      β (N*p.2) / (↑(√(p.2:ℝ)) : ℂ) := by
  unfold Y at hy
  push_cast at hy
  have hl : V ≤ (N:ℝ)*p.2 := by linarith
  have hz : 0 < (p.2:ℝ) := pos_of_mul_pos_right (hv.trans_le hl) hn.le
  have h : √((N:ℝ)/V)*√(V/((N:ℝ)*p.2)) = (√(p.2:ℝ))⁻¹ := by
    rw [← Real.sqrt_mul (by positivity),← Real.sqrt_inv]
    congr 1
    field_simp
  rw [radial,if_pos (by simpa using hl),mul_left_comm,← Complex.ofReal_mul,Int.cast_mul,
    h,Complex.ofReal_inv,div_eq_mul_inv]

end QuadraticTwists.CommonPeriod
