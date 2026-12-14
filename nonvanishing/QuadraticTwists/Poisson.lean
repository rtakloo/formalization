import QuadraticTwists.CRT

/-!
# The complete sums in §§5 and 9

The complete Fourier sum is indexed by the representatives x + q j,
0 ≤ x < q and 0 ≤ j < m, where m = c Q/q and Q is the common conductor
multiple. The additive orthogonality formula is proved below. Primitive
quadratic Gauss identities are stated as explicit inputs.
-/

open Finset
noncomputable section
namespace QuadraticTwists.Poisson

def phase (N : ℕ) (t x : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t:ℂ) * (x:ℂ) / (N:ℂ))

def Orthogonality : Prop :=
  ∀ (q m : ℕ), 0 < q → 0 < m → ∀ (t x : ℤ),
    (∑ j : Fin m, phase (q*m) t (x+q*j.val)) =
       if (m:ℤ) ∣ t then (m:ℂ)*phase q (t/m) x else 0

structure Primitive where
  q : ℕ
  pos : 0 < q
  χ : ℤ →* ℂ
  per : ∀ x k : ℤ, χ (x+q*k) = χ x
  support : ∀ k : ℤ, χ k ≠ 0 → IsCoprime k (q:ℤ)
  bound : ∀ k : ℤ, ‖χ k‖ ≤ 1
  τ : ℂ
  gauss : ∀ t : ℤ, (∑ x : Fin q, χ x.val * phase q t x.val) = τ * χ t
  abs_gauss : ‖τ‖ = Real.sqrt q
  square : τ^2 = q * χ (-1)

namespace Primitive

def complete (D : Primitive) (m : ℕ) (t : ℤ) : ℂ :=
  (∑ x : Fin D.q, ∑ j : Fin m, D.χ (x.val + (D.q:ℤ)*j.val) *
     phase (D.q*m) t (x.val + (D.q:ℤ)*j.val)) / (D.q*m : ℂ)

variable (D : Primitive) (ho : Orthogonality)
include ho

theorem evaluation {m : ℕ} (hm : 0 < m) (t : ℤ) :
    D.complete m t = if (m:ℤ) ∣ t then D.τ / D.q * D.χ (t/m) else 0 := by
  unfold complete
  simp_rw [D.per,← mul_sum,ho D.q m D.pos hm]
  split
  · simp only [mul_left_comm (D.χ _) (m:ℂ),← mul_sum,D.gauss]
    have hp := D.pos
    have h₁ : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have h₂ : (D.q:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp
    ring
  · simp

theorem quotient {m : ℕ} (hm : 0 < m) {t s : ℤ} (h : t = m*s) :
    D.complete m t = D.τ / D.q * D.χ s := by
  rw [D.evaluation ho hm,if_pos (show (m:ℤ) ∣ t from ⟨s,h⟩),h,
    Int.mul_ediv_cancel_left _ (by positivity : (m:ℤ) ≠ 0)]

theorem supported {m : ℕ} (hm : 0 < m) {t : ℤ} (h : D.complete m t ≠ 0) :
    ∃ s : ℤ, t = m*s ∧ IsCoprime s (D.q:ℤ) := by
  by_cases hd : (m:ℤ) ∣ t
  · obtain ⟨s,hs⟩ := hd
    rw [D.quotient ho hm hs] at h
    exact ⟨s,hs,D.support _ (right_ne_zero_of_mul h)⟩
  · simp [D.evaluation ho hm,hd] at h

theorem norm_bound {m : ℕ} (hm : 0 < m) (t : ℤ) :
    ‖D.complete m t‖ ≤ 1 / Real.sqrt D.q := by
  rw [D.evaluation ho hm]
  split
  · rw [norm_mul,norm_div,Complex.norm_natCast,D.abs_gauss]
    apply (mul_le_of_le_one_right (by positivity) (D.bound _)).trans
    have hq : 0 < (D.q:ℝ) := by exact_mod_cast D.pos
    rw [div_le_div_iff₀ hq (by positivity),Real.mul_self_sqrt hq.le,one_mul]
  · simp only [norm_zero]
    positivity

end Primitive

variable {c Q : ℕ} [NeZero c]
def rep (h : (ZMod c)ˣ) : ℤ := (h.val.val:ℤ)

theorem rep_cast (h : (ZMod c)ˣ) : (rep h:ZMod c) = h.val := by simp [rep]

theorem coprime (h : (ZMod c)ˣ) : IsCoprime (rep h) (c:ℤ) := by
  rw [← Separation.CRT.isUnit_residue,rep_cast]
  exact h.isUnit

theorem inverse (h : (ZMod c)ˣ) : rep h * rep h⁻¹ ≡ 1 [ZMOD c] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  simp [rep_cast]

/-- At a common period each conductor has its own repetition count. -/
structure Period (Q : ℕ) (D : Primitive) where
  copies : ℕ
  pos : 0 < copies
  exact_period : Q = copies * D.q

variable {D E : Primitive}

def summand (i : Period Q D) (j : Period Q E) (v a b : ℤ) (h : (ZMod c)ˣ) : ℂ :=
  D.complete (i.copies*c) ((Q:ℤ)*v*rep h+a) *
  E.complete (j.copies*c) ((Q:ℤ)*rep h⁻¹+b)

def P (c : ℕ) [NeZero c] (i : Period Q D) (j : Period Q E) (v a b : ℤ) : ℂ :=
  (∑ h : (ZMod c)ˣ, summand i j v a b h) / c

variable (ho : Orthogonality)
include ho

omit [NeZero c] in
theorem frequency {m : ℤ} (i : Period Q D)
    (hc : 0 < c) (hf : D.complete (i.copies*c) ((Q:ℤ)*m) ≠ 0) :
    D.q ∣ c ∧ (IsCoprime m (c:ℤ) → c = D.q) := by
  have hi := i.pos
  obtain ⟨s,hs,hunit⟩ := D.supported ho (by positivity) hf
  conv_lhs at hs => rw [i.exact_period]
  rw [Nat.cast_mul,Nat.cast_mul,mul_assoc,mul_assoc] at hs
  have he := mul_left_cancel₀ (by positivity : (i.copies:ℤ) ≠ 0) hs
  have hdiv : (D.q:ℤ) ∣ (c:ℤ) := hunit.symm.dvd_of_dvd_mul_right ⟨m,he.symm⟩
  have hq : D.q ∣ c := by exact_mod_cast hdiv
  refine ⟨hq,fun hm => Nat.dvd_antisymm ?_ hq⟩
  have hd : (c:ℤ) ∣ (D.q:ℤ) := hm.symm.dvd_of_dvd_mul_right ⟨s,he⟩
  exact_mod_cast hd

theorem zero_support (i : Period Q D) (j : Period Q E) (v : ℤ) (h : (ZMod c)ˣ)
    (hs : summand i j v 0 0 h ≠ 0) : D.q ∣ c ∧ c = E.q := by
  simp only [summand,add_zero,mul_assoc] at hs
  have hc := NeZero.pos c
  exact ⟨(frequency ho i hc (left_ne_zero_of_mul hs)).1,
    (frequency ho j hc (right_ne_zero_of_mul hs)).2 (coprime h⁻¹)⟩

theorem mixed_zero (i : Period Q D) (j : Period Q E) (v : ℤ) (hlt : E.q < D.q) :
    P c i j v 0 0 = 0 := by
  unfold P
  rw [sum_eq_zero,zero_div]
  intro h _
  by_contra hs
  obtain ⟨hd,rfl⟩ := zero_support ho i j v h hs
  exact not_le_of_gt hlt (Nat.le_of_dvd E.pos hd)


theorem square_zero (i : Period Q D) (v : ℤ) [NeZero D.q] :
    P D.q i i v 0 0 =
      (D.q.totient:ℂ) / (D.q:ℂ)^2 * D.χ (-1) * D.χ v := by
  have hq := D.pos
  have hp := i.pos
  have hn : (D.q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hsum (h : (ZMod D.q)ˣ) :
      summand i i v 0 0 h = D.χ (-1) * D.χ v / D.q := by
    have hei : (Q:ℤ) = i.copies * (D.q:ℤ) := by exact_mod_cast i.exact_period
    have hx : (Q:ℤ)*v*rep h + 0 = ((i.copies*D.q:ℕ):ℤ)*(v*rep h) := by
      rw [Nat.cast_mul,hei]; ring
    have hy : (Q:ℤ)*rep h⁻¹ + 0 = ((i.copies*D.q:ℕ):ℤ)*rep h⁻¹ := by
      rw [Nat.cast_mul,hei,add_zero]
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp (inverse h).symm
    have he : D.χ (rep h)*D.χ (rep h⁻¹) = 1 := by
      rw [← map_mul,show rep h*rep h⁻¹ = 1 + D.q*k by linarith only [hk],D.per,map_one]
    rw [summand,D.quotient ho (by positivity) hx,D.quotient ho (by positivity) hy,map_mul]
    calc
      _ = D.τ^2 * D.χ v * (D.χ (rep h)*D.χ (rep h⁻¹)) / (D.q:ℂ)^2 := by
        field_simp
        ring
      _ = _ := by rw [D.square,he]; field_simp; ring
  simp_rw [P,hsum]
  rw [sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
  ring

theorem congruences (i : Period Q D) (j : Period Q E) {v a b : ℤ} (h : (ZMod c)ˣ)
    (hs : summand i j v a b h ≠ 0) :
    (c:ℤ) ∣ Q*v*rep h+a ∧ (c:ℤ) ∣ Q*rep h⁻¹+b := by
  have hc := NeZero.pos c
  have hi := i.pos
  have hj := j.pos
  unfold summand at hs
  obtain ⟨s,hs',_⟩ := D.supported ho (by positivity) (left_ne_zero_of_mul hs)
  obtain ⟨t,ht',_⟩ := E.supported ho (by positivity) (right_ne_zero_of_mul hs)
  exact ⟨⟨i.copies*s,by rw [hs',Nat.cast_mul];ring⟩,
    ⟨j.copies*t,by rw [ht',Nat.cast_mul];ring⟩⟩

theorem support (i : Period Q D) (j : Period Q E) {v a b : ℤ} (hp : P c i j v a b ≠ 0) :
    (c:ℤ) ∣ Q^2*v-a*b ∧ (c.gcd Q:ℤ) ∣ a ∧ (c.gcd Q:ℤ) ∣ b := by
  obtain ⟨h,_,hh⟩ := exists_ne_zero_of_sum_ne_zero (div_ne_zero_iff.mp hp).1
  obtain ⟨ha,hb⟩ := congruences ho i j h hh
  have hc : (c.gcd Q:ℤ) ∣ (c:ℤ) := by exact_mod_cast Nat.gcd_dvd_left c Q
  have hq : (c.gcd Q:ℤ) ∣ (Q:ℤ) := by exact_mod_cast Nat.gcd_dvd_right c Q
  refine ⟨?_,(dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hq v) _)).mp (hc.trans ha),
    (dvd_add_right (dvd_mul_of_dvd_left hq _)).mp (hc.trans hb)⟩
  obtain ⟨m,hm⟩ := ha
  obtain ⟨n,hn⟩ := hb
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp (inverse h)
  refine ⟨(Q:ℤ)^2*v*k + Q*v*rep h*n - m*b,?_⟩
  linear_combination (Q:ℤ)^2*v*hk + (Q:ℤ)*v*rep h*hn - b*hm


open Separation.CRT

omit ho in
theorem count_scaled {g C : ℕ} [NeZero g] [NeZero C] {q B : ℤ}
    (h : IsCoprime (C:ℤ) q) (S : Finset ((ZMod (g*C))ˣ))
    (hs : ∀ u ∈ S, (C:ℤ) ∣ q*rep u⁻¹ + B) : S.card ≤ g := by
  obtain ⟨i,j,he⟩ := h
  have hr : (C:ℤ) ∣ q*(-j*B) + B := ⟨i*B,by linear_combination -B*he⟩
  let e := Equiv.ofBijective _ (inverse_fiber (g:=g) (show IsCoprime (C:ℤ) q from ⟨i,j,he⟩) hr)
  let f : S → Fiber g C q B := fun u =>
    ⟨(u.val⁻¹).val,rep u.val⁻¹,rep_cast _,hs _ u.property⟩
  have hinj : Function.Injective f := by
    intro u w hh
    apply Subtype.ext
    apply inv_injective
    apply Units.ext
    exact congrArg Subtype.val hh
  have hcard := Fintype.card_le_of_injective (fun x => e.symm (f x)) (e.symm.injective.comp hinj)
  simpa [ZMod.card] using hcard

omit ho in
theorem count_classes {b : ℤ} (S : Finset ((ZMod c)ˣ))
    (hs : ∀ u ∈ S, (c:ℤ) ∣ (Q:ℤ)*rep u⁻¹ + b) : S.card ≤ c.gcd Q := by
  let g := c.gcd Q
  let C := c/g
  let q := Q/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left Q (NeZero.pos c)
  have hc : c = g*C := (Nat.mul_div_cancel' (Nat.gcd_dvd_left c Q)).symm
  have hq : Q = g*q := (Nat.mul_div_cancel' (Nat.gcd_dvd_right c Q)).symm
  have hi : IsCoprime (C:ℤ) (q:ℤ) := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    simpa using Nat.coprime_div_gcd_div_gcd hg
  haveI : NeZero g := ⟨hg.ne'⟩
  haveI : NeZero C := ⟨fun H => NeZero.ne c (by rw [hc,H,mul_zero])⟩
  change S.card ≤ g
  generalize hG : g = G at *
  generalize hC : C = C' at *
  generalize hQ : q = Q' at *
  subst c
  subst Q
  by_cases hn : S.Nonempty
  · obtain ⟨h,hh⟩ := hn
    have hb : (G:ℤ) ∣ b := by
      have hs' := hs h hh
      rw [Nat.cast_mul,Nat.cast_mul] at hs'
      exact (dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).mp
        ((dvd_mul_right _ _).trans hs')
    obtain ⟨B,rfl⟩ := hb
    apply count_scaled (B:=B) hi S
    intro u hu
    have h₁ := hs u hu
    rw [Nat.cast_mul,Nat.cast_mul,mul_assoc,← mul_add] at h₁
    exact Int.dvd_of_mul_dvd_mul_left (by positivity) h₁
  · simp [not_nonempty_iff_eq_empty.mp hn]

theorem weighted_bound (i : Period Q D) (j : Period Q E) (v a b : ℤ) :
    ‖(c:ℂ) * Q * P c i j v a b‖ ≤
      (Q:ℝ) / Real.sqrt ((D.q:ℝ)*E.q) * c.gcd Q := by
  classical
  let S := univ.filter (fun h : (ZMod c)ˣ => summand i j v a b h ≠ 0)
  have hs : S.card ≤ c.gcd Q := count_classes (b:=b) S fun h hh =>
    (congruences ho i j h (mem_filter.mp hh).2).2
  have hc := NeZero.pos c
  have hi := i.pos
  have hj := j.pos
  have hb : ‖∑ h ∈ S, summand i j v a b h‖ ≤
      (c.gcd Q:ℝ) * (1/Real.sqrt D.q * (1/Real.sqrt E.q)) := by
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum (g:=fun _ => 1/Real.sqrt D.q * (1/Real.sqrt E.q)) ?_).trans
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
    · intro h _
      rw [summand,norm_mul]
      exact mul_le_mul (D.norm_bound ho (by positivity) _) (E.norm_bound ho (by positivity) _)
        (norm_nonneg _) (by positivity)
  have hne : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  unfold P
  rw [mul_comm (c:ℂ),mul_assoc,mul_div_cancel₀ _ hne,norm_mul,Complex.norm_natCast,
    ← sum_filter_of_ne (p:=fun h => summand i j v a b h ≠ 0) (fun _ _ h => h)]
  apply (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ Q)).trans
  rw [Real.sqrt_mul (by positivity)]
  exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv]; ring)


def individual (D : Primitive) : Period D.q D := ⟨1,by decide,by simp⟩

variable {g C : ℕ} [NeZero g] [NeZero C] {q A B L v : ℤ}

omit ho [NeZero g] [NeZero C] in
theorem fiber_dvd (j : Fiber g C q B) {r : ℤ}
    (he : (r:ZMod (g*C)) = j.val) : (C:ℤ) ∣ q*r+B := by
  obtain ⟨x,hx,h⟩ := j.property
  obtain ⟨b,hb⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp (hx.trans he.symm)
  rw [Nat.cast_mul] at hb
  obtain ⟨t,ht⟩ := h
  exact ⟨t + q*g*b,by linear_combination ht + q*hb⟩

omit ho in
theorem quotient_pair (hq : IsCoprime (C:ℤ) q) (he : A*B+C*L=q^2*v)
    (h : (ZMod (g*C))ˣ) (ht : (C:ℤ) ∣ q*rep h⁻¹+B) :
    ∃ s t : ℤ, C*s=q*v*rep h+A ∧ C*t=q*rep h⁻¹+B := by
  obtain ⟨n,hn⟩ := Int.modEq_iff_dvd.mp (inverse h).symm
  rw [Nat.cast_mul] at hn
  obtain ⟨t,ht⟩ := ht
  obtain ⟨s,hs⟩ := Separation.first_congruence hq
    (show rep h * rep h⁻¹ = 1 + C*(g*n) by linarith only [hn]) ht.symm he
  exact ⟨s,t,hs.symm,ht.symm⟩

theorem scaled_entry (hQ : (D.q:ℤ) = g*q) {s t : ℤ} (h : (ZMod (g*C))ˣ)
    (hs : C*s=q*v*rep h+A) (ht : C*t=q*rep h⁻¹+B) :
    (D.q:ℂ) * summand (individual D) (individual D) v (g*A) (g*B) h =
      D.χ (-1) * (D.χ s * D.χ t) := by
  have hc := NeZero.pos C
  have hg := NeZero.pos g
  have h₁ : (D.q:ℤ)*v*rep h + g*A = ((g*C:ℕ):ℤ)*s := by
    rw [hQ,Nat.cast_mul]; linear_combination -(g:ℤ)*hs
  have h₂ : (D.q:ℤ)*rep h⁻¹ + g*B = ((g*C:ℕ):ℤ)*t := by
    rw [hQ,Nat.cast_mul]; linear_combination -(g:ℤ)*ht
  unfold summand individual
  simp only [one_mul,D.quotient ho (by positivity : 0<g*C) h₁,D.quotient ho (by positivity : 0<g*C) h₂]
  have hn : (D.q:ℂ) ≠ 0 := by exact_mod_cast D.pos.ne'
  field_simp
  linear_combination ((D.q:ℂ)*D.χ s * D.χ t)*D.square

set_option maxHeartbeats 600000 in
/-- From the product of the complete sums in (5.4) to the inverse
fiber in (7.3). The omitted nonunits and failed congruences contribute
zero. This identity also covers a vanishing sum. -/
theorem poisson_to_fiber (hQ : (D.q:ℤ) = g*q) (hq : IsCoprime (C:ℤ) q)
    (he : A*B+C*L=q^2*v) [Fintype (Fiber g C q B)]
    (K : Fiber g C q B → ℂ) (hK : LocalTerm D.χ A v K) :
    ((g*C:ℕ):ℂ) * D.q * P (g*C) (individual D) (individual D) v (g*A) (g*B)
      = D.χ (-1) * ∑ r, K r := by
  classical
  let S := univ.filter fun h : (ZMod (g*C))ˣ => (C:ℤ) ∣ q*rep h⁻¹+B
  let T := univ.filter fun j : Fiber g C q B => IsUnit j.val
  let f := fun h : (ZMod (g*C))ˣ => summand (individual D) (individual D) v (g*A) (g*B) h
  have h₁ : ∑ h ∈ S, f h = ∑ h, f h := by
    apply sum_filter_of_ne
    intro h _ hf
    have hh := (congruences ho (individual D) (individual D) h hf).2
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
    exact scaled_entry ho hQ h hs ht


omit ho in
theorem roots_sum {m : ℕ} (hm : 0 < m) (t : ℤ) :
    (∑ j : Fin m, Complex.exp (2*Real.pi*Complex.I*t/m)^j.val) =
      if (m:ℤ) ∣ t then (m:ℂ) else 0 := by
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let r := Complex.exp (2*Real.pi*Complex.I*t/m)
  by_cases h : (m:ℤ) ∣ t
  · rw [if_pos h]
    obtain ⟨k,rfl⟩ := h
    rw [show 2*(Real.pi:ℂ)*Complex.I*↑((m:ℤ)*k)/m = k*(2*Real.pi*Complex.I) by
      push_cast; field_simp; ring]
    simp [Complex.exp_int_mul_two_pi_mul_I]
  · rw [if_neg h]
    have hr : r ≠ 1 := by
      intro he
      obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp he
      have h' : (t:ℂ) = m*(k:ℂ) := by
        apply mul_left_cancel₀ (show 2*(Real.pi:ℂ)*Complex.I ≠ 0 from
          mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero)
        rw [(div_eq_iff hn).mp hk]
        ring
      exact h ⟨k,by exact_mod_cast h'⟩
    have he : r^m = 1 := by
      unfold r
      rw [← Complex.exp_nat_mul,show (m:ℂ)*(2*Real.pi*Complex.I*t/m) =
        (t:ℂ)*(2*Real.pi*Complex.I) by field_simp; ring]
      exact Complex.exp_int_mul_two_pi_mul_I t
    change (∑ j : Fin m, r^j.val) = 0
    rw [← Finset.sum_range (fun j : ℕ => r^j)]
    apply mul_right_cancel₀ (sub_ne_zero.mpr hr)
    rw [geom_sum_mul,he,sub_self,zero_mul]

omit ho in
theorem additive : Orthogonality := by
  intro q m hq hm t x
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hn' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hf (j : Fin m) : phase (q*m) t (x + q*j.val) =
      phase (q*m) t x * Complex.exp (2*Real.pi*Complex.I*t/m)^j.val := by
    unfold phase
    rw [← Complex.exp_nat_mul,← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  simp_rw [hf,← Finset.mul_sum,roots_sum hm]
  split
  · rename_i h
    obtain ⟨u,rfl⟩ := h
    rw [Int.mul_ediv_cancel_left _ (by positivity : (m:ℤ) ≠ 0),mul_comm]
    unfold phase
    congr 2
    push_cast
    field_simp
    ring
  · simp


omit ho in
theorem other_moduli (i : Period Q D) (j : Period Q E) (v : ℤ) (hn : c ≠ E.q) :
    P c i j v 0 0 = 0 := by
  unfold P
  rw [sum_eq_zero,zero_div]
  intro h _
  by_contra hs
  exact hn (zero_support additive i j v h hs).2

omit ho in
theorem five_seven (i : Period Q D) (j : Period Q E) (v a b : ℤ)
    (hp : P c i j v a b ≠ 0) :
    (c:ℤ) ∣ Q^2*v-a*b ∧ (c.gcd Q:ℤ) ∣ a ∧ (c.gcd Q:ℤ) ∣ b ∧
    ‖(c:ℂ) * Q * P c i j v a b‖ ≤
      (Q:ℝ) / Real.sqrt ((D.q:ℝ)*E.q) * c.gcd Q := by
  obtain ⟨ha,hg,hb⟩ := support additive i j hp
  exact ⟨ha,hg,hb,weighted_bound additive i j v a b⟩

omit ho [NeZero g] [NeZero C] in
theorem dyadic_cases {a d : ℕ} [NeZero d] (h : d ∣ a)
    (ha : ∃ α : ℕ, a = 2^α) (hd : d ∣ g) (hd' : (a:ℤ) ∣ q*d)
    (hq : IsCoprime (C:ℤ) q) (hb : IsCoprime B (C:ℤ)) :
    Cases a d g C q B := by
  refine ⟨hd,hd',?_,?_⟩
  · rw [ZMod.isUnit_iff_coprime,ZMod.isUnit_iff_coprime]
    exact fun hc => hc.of_dvd_right h
  intro he
  have heven : (2:ℤ) ∣ (C:ℤ) := by
    have he' : 2 ∣ C := by
      by_contra hh
      apply he
      rw [ZMod.isUnit_iff_coprime]
      obtain ⟨α,rfl⟩ := ha
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr hh).symm.pow_right α
    exact_mod_cast he'
  have trans {x : ℤ} (hx : IsCoprime x (C:ℤ)) : IsCoprime x (a:ℤ) := by
    obtain ⟨α,rfl⟩ := ha
    push_cast
    exact (hx.of_isCoprime_of_dvd_right heven).pow_right
  have hqa := trans hq.symm
  have ha' : a ∣ d := by exact_mod_cast hqa.symm.dvd_of_dvd_mul_left hd'
  have hda := Nat.dvd_antisymm h ha'
  subst a
  refine ⟨rfl,isUnit_residue.mpr hqa,?_⟩
  intro y
  obtain ⟨m,rfl⟩ := ZMod.intCast_surjective y
  have hw := trans (hb.neg_left.add_mul_right_left m)
  rw [show -B + m*(C:ℤ) = (C:ℤ)*m-B by ring] at hw
  simpa using (isUnit_residue.mpr hw)

set_option maxHeartbeats 800000 in
omit ho in
/-- The normalized Poisson coefficient in the square case. Input is the
standard primary decomposition of a primitive quadratic character and
the corresponding CRT ring equivalence. All constants are explicit.
The separation is simultaneous on the scaled domain, including terms
where the coefficient vanishes. -/
theorem full_separation {a d q₀ : ℕ} [NeZero d] [NeZero a]
    (hQ : D.q = g*q₀)
    (s : Finset ℕ) (hp : ∀ p ∈ s, 1 ≤ p) (hg : (∏ p ∈ s, p) ≤ g)
    {R : (↥s) → Type} [∀ p, Field (R p)] [∀ p, DecidableEq (R p)] [∀ p, Fintype (R p)]
    (hc : ∀ p, Fintype.card (R p) = p.val)
    (e : ZMod g ≃+* ZMod d × (∀ p, R p))
    (T : Two a d) (F : Extra q₀) (χ : ∀ p, Separation.Quad (R p))
    (ha : ∃ α : ℕ, a = 2^α) (hdg : d ∣ g) (haq : (a:ℤ) ∣ (q₀:ℤ)*d)
    (hχ : CharacterProduct D.χ T F χ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (G : ℤ × ℤ → ℕ × ℤ → ℤ → ℂ), Separation.Split n G ∧
      (n:ℝ) ≤ (4096 * 4^⌈(4:ℝ)^ε⁻¹⌉₊) * g * (D.q:ℝ)^ε ∧
    ∀ (A B : ℤ) (C : ℕ) [NeZero C] (L v : ℤ),
      IsCoprime (C:ℤ) q₀ → IsCoprime B (C:ℤ) → A*B+C*L=(q₀:ℤ)^2*v →
      ((g*C:ℕ):ℂ) * D.q * P (g*C) (individual D) (individual D) v (g*A) (g*B) =
        G (A,B) (C,L) v := by
  have hgq : g ≤ D.q := Nat.le_of_dvd D.pos ⟨q₀,hQ⟩
  have hq' : (D.q:ℤ) = (g:ℤ)*q₀ := by exact_mod_cast hQ
  obtain ⟨n,G,hG,hn,he⟩ := separation s hp hg hgq hc e T F χ D.χ hχ hε
  have hsg : Separation.Split 1 (fun (_ : ℤ × ℤ) (_ : ℕ × ℤ) (_ : ℤ) => D.χ (-1)) := by
    simpa using Separation.atom (fun _ : ℤ × ℤ => D.χ (-1)) (fun _ : ℕ × ℤ => 1)
      (fun _ : ℤ => 1) (fun _ => D.bound _) (by simp) (by simp)
  have h := hsg.mul hG
  rw [one_mul] at h
  refine ⟨n,_,h,hn,?_⟩
  intro A B C _ L v hq hb hsc
  have hd := dyadic_cases T.divides ha hdg haq hq hb
  have per : ∀ x y : ℤ, x ≡ y [ZMOD (g:ℤ)*q₀] → D.χ x = D.χ y := by
    intro x y hxy
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hxy
    rw [← hq'] at hk
    rw [show y = x + D.q*k by linarith only [hk],D.per]
  obtain ⟨K,hK⟩ := localTerm_exists D.χ per A L v hq hsc
  classical
  letI : Fintype (Fiber g C q₀ B) := by
    unfold Fiber
    infer_instance
  exact (poisson_to_fiber additive hq' hq hsc K hK).trans
    (congrArg (fun z => D.χ (-1) * z) (he A B C L v hq hb hsc hd K hK))

end QuadraticTwists.Poisson
