import QuadraticTwists.ScaledSupport
import QuadraticTwists.Scaled

/-! # From the supported Poisson frequencies to primitive lattice rows
The change of variables keeps the signs and the divisor of the common
period. The inverse also recovers the fourth variable, so the leading
sum has no hidden multiplicity. -/
noncomputable section
namespace QuadraticTwists.Scaled
open Finset SaddleSum MobiusBox Poisson
open scoped Classical

variable {g Q N v : ℕ} {s : Bool} {r : MobiusBox.Row} {D E : Primitive}

abbrev Index := Σ _ : ℕ, Bool × MobiusBox.Row
abbrev Frequency := Σ _ : ℕ, Triple

def rows (Q N : ℕ) : Finset Index :=
  Q.divisors.sigma fun g =>
    univ ×ˢ ((domain (Q/g) N).filter fun r => free (Q/g) r ∧ primitive r)

def frequencies (Q N : ℕ) : Finset Frequency :=
  (Icc 1 N).sigma fun v => candidates (Q^2*v)

def restore (z : Index) : Frequency :=
  ⟨z.2.2.2.2, triple z.1 z.2.1 z.2.2⟩

def recoverIndex (Q : ℕ) (z : Frequency) : Index :=
  let t := z.2
  let g := t.1.gcd Q
  ⟨g, decide (0 < t.2.1), (t.2.1.natAbs/g,t.2.2.natAbs/g),
    (t.1/g, y (Q^2*z.1) t/(g*t.1)),z.1⟩

theorem mem_rows : (⟨g,s,r⟩ : Index) ∈ rows Q N ↔
    g ∈ Q.divisors ∧ r ∈ domain (Q/g) N ∧ free (Q/g) r ∧ primitive r := by
  simp only [rows,mem_sigma,mem_product,mem_univ,true_and,mem_filter]

theorem index_y (hd : g ∈ Q.divisors) (hr : r ∈ domain (Q/g) N) (s : Bool) :
    y (Q^2*r.2.2) (triple g s r) = (g*(g*r.2.1.1))*r.2.1.2 := by
  rw [y_triple (Nat.dvd_of_mem_divisors hd) s hr]
  unfold size
  ring

theorem restores (Q N : ℕ) : Set.MapsTo restore ↑(rows Q N) ↑(frequencies Q N) := by
  rintro ⟨g,s,r⟩ hz
  obtain ⟨hd,hr,_⟩ := mem_rows.mp hz
  obtain ⟨hx,hy,hv,hn,_⟩ := mem_domain.mp hr
  have hg := Nat.pos_of_mem_divisors hd
  have hc := Nat.pos_of_mul_pos_right hy
  have hl := Nat.pos_of_mul_pos_left hy
  have hab : 0 < (triple g s r).2.1 * (triple g s r).2.2 := by
    have ha := Nat.pos_of_mul_pos_right hx
    have hb := Nat.pos_of_mul_pos_left hx
    cases s <;> simp [triple,signed] <;> positivity
  have hy' := index_y hd hr s
  refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨hv,hn⟩,mem_candidates.mpr
    ⟨Nat.mul_pos hg hc,hab,?_,?_⟩⟩
  · change x (triple g s r) < Q^2*r.2.2
    apply Nat.lt_of_sub_pos
    rw [show Q^2*r.2.2-x (triple g s r) = _ from hy']
    positivity
  · change g*r.2.1.1 ∣ y (Q^2*r.2.2) (triple g s r)
    rw [hy']
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem index_inverse (hd : g ∈ Q.divisors) (hr : r ∈ domain (Q/g) N) (hf : free (Q/g) r)
    (s : Bool) : recoverIndex Q (restore ⟨g,s,r⟩) = ⟨g,s,r⟩ := by
  have hg := Nat.pos_of_mem_divisors hd
  have ha := Nat.pos_of_mul_pos_right (mem_domain.mp hr).1
  have hc := Nat.pos_of_mul_pos_right (mem_domain.mp hr).2.1
  have hgcd : (g*r.2.1.1).gcd Q = g := by
    calc
      _ = (g*r.2.1.1).gcd (g*(Q/g)) := by rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
      _ = g := by rw [Nat.gcd_mul_left,show r.2.1.1.gcd (Q/g) = 1 from hf,mul_one]
  dsimp only [recoverIndex,restore]
  rw [index_y hd hr s]
  dsimp only [triple]
  rw [hgcd,Nat.mul_div_cancel_left _ hg,Nat.mul_div_cancel_left _ (by positivity : 0 < g*(g*r.2.1.1))]
  have hs : decide (0 < (g:ℤ)*signed s r.1.1) = s := by
    have ht : (0:ℤ) < (g:ℤ)*r.1.1 := by positivity
    cases s <;> simp [signed,ht,ht.le]
  rw [hs]
  simp only [Int.natAbs_mul,Int.natAbs_natCast,signed_abs,Nat.mul_div_cancel_left _ hg]

theorem restore_inj (Q N : ℕ) : Set.InjOn restore ↑(rows Q N) := by
  have h : Set.LeftInvOn (recoverIndex Q) restore ↑(rows Q N) := by
    rintro ⟨g,s,r⟩ hz
    obtain ⟨hd,hr,hf,_⟩ := mem_rows.mp hz
    exact index_inverse hd hr hf s
  exact h.injOn

theorem scaled_pair {a b : ℤ} (ha : (g:ℤ) ∣ a) (hb : (g:ℤ) ∣ b) (h : 0 < a*b) :
    ∃ (s : Bool) (A B : ℕ), a = g*signed s A ∧ b = g*signed s B := by
  have h₁ : g ∣ a.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr ha
  have h₂ : g ∣ b.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hb
  have e₁ : (g:ℤ)*(↑(a.natAbs/g):ℤ) = |a| := by
    rw [← Nat.cast_mul,Nat.mul_div_cancel' h₁,Int.natCast_natAbs]
  have e₂ : (g:ℤ)*(↑(b.natAbs/g):ℤ) = |b| := by
    rw [← Nat.cast_mul,Nat.mul_div_cancel' h₂,Int.natCast_natAbs]
  rcases mul_pos_iff.mp h with h | h
  · exact ⟨true,a.natAbs/g,b.natAbs/g,(e₁.trans (abs_of_pos h.1)).symm,
      (e₂.trans (abs_of_pos h.2)).symm⟩
  · refine ⟨false,a.natAbs/g,b.natAbs/g,?_,?_⟩
    · rw [signed,if_neg (by decide),mul_neg,e₁,abs_of_neg h.1,neg_neg]
    · rw [signed,if_neg (by decide),mul_neg,e₂,abs_of_neg h.2,neg_neg]

theorem row_exists (i : Period Q D) (j : Period Q E) {C A B : ℕ}
    (hd : g ∈ Q.divisors) (hc : 0 < C) (hf : C.Coprime (Q/g)) (hv : v ∈ Icc 1 N)
    (ht : Candidate (Q^2*v) (g*C,(g:ℤ)*signed s A,(g:ℤ)*signed s B))
    (hp : coefficient i j v (g*C,(g:ℤ)*signed s A,(g:ℤ)*signed s B) ≠ 0) :
    ∃ L : ℕ, (⟨g,s,(A,B),(C,L),v⟩ : Index) ∈ rows Q N := by
  have hg := Nat.pos_of_mem_divisors hd
  have hQ := (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)).symm
  have hm : x (g*C,(g:ℤ)*signed s A,(g:ℤ)*signed s B) = g^2 * (A*B) :=
    x_triple g s ((A,B),(C,0),v)
  have hx := x_pos ht
  rw [hm] at hx
  have hab : 0 < A*B := Nat.pos_of_mul_pos_left hx
  have hlt : A*B < (Q/g)^2*v := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (g^2))
    rw [← mul_assoc (g^2) ((Q/g)^2),← mul_pow,← hQ,← hm]
    exact ht.2.2.1
  obtain ⟨hdiv,hprim⟩ := Scaled.support i j hg hc hQ hf hp
  rw [signed_abs] at hprim
  have hdiv' : C ∣ (Q/g)^2*v-A*B := by
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_sub hlt.le,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul]
    cases s <;> simpa only [signed,if_true,Bool.false_eq_true,if_false,neg_mul_neg] using hdiv
  obtain ⟨L,hL⟩ := hdiv'
  exact ⟨L,mem_rows.mpr ⟨hd,mem_domain.mpr ⟨hab,
    show 0 < C*L by omega, (mem_Icc.mp hv).1,(mem_Icc.mp hv).2,
    show A*B+C*L = (Q/g)^2*v by omega⟩,hf,hprim⟩⟩

/-- Off the image, the Poisson coefficient vanishes. -/
theorem covered (i : Period Q D) (j : Period Q E)
    {z : Frequency} (hz : z ∈ frequencies Q N) (hp : coefficient i j z.1 z.2 ≠ 0) :
    z ∈ restore '' ↑(rows Q N) := by
  obtain ⟨v,t⟩ := z
  obtain ⟨hv,ht⟩ := mem_sigma.mp hz
  have ht' : Candidate (Q^2*v) t := mem_candidates.mp ht
  letI : NeZero t.1 := ⟨ht'.1.ne'⟩
  change coefficient i j v t ≠ 0 at hp
  have hp' := hp
  rw [coefficient_eq] at hp'
  let g := t.1.gcd Q
  let C := t.1 / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left Q ht'.1
  have hd : g ∈ Q.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,(period_pos i).ne'⟩
  have he : g*C = t.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hc : 0 < C := Nat.pos_of_mul_pos_left (he.symm.trans_gt ht'.1)
  have hf : C.Coprime (Q/g) := Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨_,ha,hb,_⟩ := five_seven i j _ _ _ hp'
  obtain ⟨s,A,B,ha',hb'⟩ := scaled_pair ha hb ht'.2.1
  have eq : (g*C,(g:ℤ)*signed s A,(g:ℤ)*signed s B) = t := by rw [he,← ha',← hb']
  obtain ⟨L,hL⟩ := row_exists (s := s) (A := A) (B := B) i j hd hc hf hv
    (by rw [eq]; exact ht') (by rw [eq]; exact hp)
  exact ⟨⟨g,s,(A,B),(C,L),v⟩,hL,congrArg (fun u : Triple => (⟨v,u⟩ : Frequency)) eq⟩

/-- This identity works at every finite cutoff and for arbitrary
complex weights, including those obtained by Mellin separation. -/
theorem reindex {Q : ℕ} {D E : Primitive} (i : Period Q D) (j : Period Q E)
    (N : ℕ) (F : ℕ → Triple → ℂ) :
    (∑ v ∈ Icc 1 N, ∑ t ∈ candidates (Q^2*v), coefficient i j v t * F v t) =
    ∑ g ∈ Q.divisors, ∑ s : Bool, ∑ r ∈ domain (Q/g) N,
      if free (Q/g) r ∧ primitive r then
        coefficient i j r.2.2 (triple g s r) * F r.2.2 (triple g s r) else 0 := by
  let H : Frequency → ℂ := fun z => coefficient i j z.1 z.2 * F z.1 z.2
  rw [sum_sigma']
  calc
    _ = ∑ z ∈ rows Q N, H (restore z) := by
      symm
      refine sum_of_injOn restore (restore_inj Q N) (restores Q N) ?_ (fun _ _ => rfl)
      intro z hz hout
      have h : coefficient i j z.1 z.2 = 0 :=
        by_contra fun hp => hout (covered i j hz hp)
      rw [h,zero_mul]
    _ = _ := by
      simp only [rows,sum_sigma,sum_product,sum_filter,H,restore]

end QuadraticTwists.Scaled
