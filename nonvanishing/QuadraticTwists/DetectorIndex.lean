import QuadraticTwists.DetectorMean

/-! # The prime and ordered semiprime support of the detector in §14 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint
open Filter Topology Real Finset Sieve Projection TraceError
open scoped Classical

section
variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

/-- The detector may vary the twist independently of the common family. -/
def UAt (J : Instance) (D : Twist) (i : Fin J.F.d) :=
  let X := K J ^ dl.a
  (∑ p ∈ primes (X^2), if 1/100 ≤ time X p ∧ time X p ≤ 3/2
    then alpha D p * b₁ (time X p) * eigen J.F i p else 0) +
  ∑ p ∈ primes (X^2), ∑ r ∈ primes (X^2),
    if Region (time X p) (time X r)
    then alpha D (p*r) * b₂ (time X p) (time X r) * eigen J.F i (p*r) else 0

theorem UAt_self (J : Instance) : UAt J J.D = U J := rfl

/-- The two scalar sums remaining after the Petersson diagonal. -/
def scalar (J : Instance) (D E : Twist) :=
  let X := K J ^ dl.a
  (∑ p ∈ primes (X^2), if 1/100 ≤ time X p ∧ time X p ≤ 3/2
    then alpha D p * alpha E p * b₁ (time X p)^2 else 0) +
  ∑ p ∈ primes (X^2), ∑ r ∈ primes (X^2),
    if Region (time X p) (time X r)
    then alpha D (p*r) * alpha E (p*r) * b₂ (time X p) (time X r)^2 else 0

end

namespace DetectorIndex

abbrev Ix := ℕ ⊕ ℕ × ℕ

def active (X : ℝ) : Finset Ix :=
  let P := primes (X^2)
  (P.filter fun p => 1/100 ≤ time X p ∧ time X p ≤ 3/2).disjSum
    ((P ×ˢ P).filter fun pr => Region (time X pr.1) (time X pr.2))

def idx : Ix → ℕ
  | .inl p => p
  | .inr (p,r) => p*r

def factorAt (X : ℝ) (D : Twist) : Ix → ℝ
  | .inl p => alpha D p * b₁ (time X p)
  | .inr (p,r) => alpha D (p*r) * b₂ (time X p) (time X r)

section
variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

theorem detector_expansion (J : Instance) (D : Twist) (i : Fin J.F.d) :
    UAt J D i = ∑ a ∈ active (K J ^ dl.a), factorAt (K J ^ dl.a) D a * eigen J.F i (idx a) := by
  simp only [UAt,active,sum_disj_sum,sum_filter,sum_product,factorAt,idx]

theorem scalar_expansion (J : Instance) (D E : Twist) :
    scalar J D E =
      ∑ a ∈ active (K J ^ dl.a), factorAt (K J ^ dl.a) D a * factorAt (K J ^ dl.a) E a := by
  simp only [scalar,active,sum_disj_sum,sum_filter,sum_product,factorAt]
  congr 1
  · refine sum_congr rfl fun p _ => ?_
    split <;> ring
  · refine sum_congr rfl fun p _ => sum_congr rfl fun r _ => ?_
    split <;> ring

end

variable {X : ℝ} {p r : ℕ}

theorem single (h : Sum.inl p ∈ active X) :
    p.Prime ∧ 1/100 ≤ time X p ∧ time X p ≤ 3/2 := by
  rw [active,inl_mem_disjSum,mem_filter] at h
  exact ⟨(mem_filter.mp h.1).2,h.2⟩

theorem double (h : Sum.inr (p,r) ∈ active X) :
    p.Prime ∧ r.Prime ∧ Region (time X p) (time X r) := by
  rw [active,inr_mem_disjSum,mem_filter,mem_product] at h
  exact ⟨(mem_filter.mp h.1.1).2,(mem_filter.mp h.1.2).2,h.2⟩

/-- With p ordered before r in logarithmic time, the integer p*r has
exactly one representation among the active labels. -/
theorem injective (X : ℝ) : Set.InjOn idx ↑(active X) := by
  rintro (p|⟨p,r⟩) ha (q|⟨q,t⟩) hb he <;> simp only [idx] at he
  · exact congrArg Sum.inl he
  · obtain ⟨hq,ht,_⟩ := double hb
    exact (Nat.not_prime_mul hq.ne_one ht.ne_one (he ▸ (single ha).1)).elim
  · obtain ⟨hp,hr,_⟩ := double ha
    exact (Nat.not_prime_mul hp.ne_one hr.ne_one (he.symm ▸ (single hb).1)).elim
  · obtain ⟨hp,hr,h₁⟩ := double ha
    obtain ⟨hq,ht,h₂⟩ := double hb
    have hd : p ∣ q*t := he ▸ dvd_mul_right _ _
    rcases hp.dvd_mul.mp hd with hq'|ht'
    · have e := (Nat.prime_dvd_prime_iff_eq hp hq).mp hq'
      subst q
      rw [Nat.eq_of_mul_eq_mul_left hp.pos he]
    · have e := (Nat.prime_dvd_prime_iff_eq hp ht).mp ht'
      subst t
      rw [mul_comm q p] at he
      have f := Nat.eq_of_mul_eq_mul_left hp.pos he
      subst q
      exact (lt_asymm (support h₁).2.1 (support h₂).2.1).elim

theorem range_bound (hX : 1 < X) {a : Ix} (ha : a ∈ active X) :
    0 < idx a ∧ (idx a:ℝ) ≤ X^2 := by
  rcases a with p|⟨p,r⟩
  · obtain ⟨hp,hl,hu⟩ := single ha
    exact ⟨hp.pos,(time_range hX hp.pos hl (by linarith)).2⟩
  · obtain ⟨hp,hr,h⟩ := double ha
    exact ⟨Nat.mul_pos hp.pos hr.pos,(semi_range hX hp.pos hr.pos h).2⟩

theorem coprime (hX : 1 < X) {s : ℕ} (hs : 0 < s) (hs' : (s:ℝ) < X^(1/100:ℝ))
    {a : Ix} (ha : a ∈ active X) : s.Coprime (idx a) := by
  have hc (p : ℕ) (hp : p.Prime) (hl : 1/100 ≤ time X p) (hu : time X p ≤ 2) :
      s.Coprime p := by
    have h : (s:ℝ) < p := hs'.trans_le (time_range hX hp.pos hl hu).1
    exact (hp.coprime_iff_not_dvd.mpr fun hd =>
      (not_le.mpr (by exact_mod_cast h : s < p)) (Nat.le_of_dvd hs hd)).symm
  rcases a with p|⟨p,r⟩
  · obtain ⟨hp,hl,hu⟩ := single ha
    exact hc p hp hl (by linarith)
  · obtain ⟨hp,hr,h⟩ := double ha
    obtain ⟨hl,ht,hu,_⟩ := support h
    exact (hc p hp hl (by linarith)).mul_right (hc r hr (by linarith) (by linarith))

theorem alpha_le_one (D : Twist) {n : ℕ} (hn : 0 < n) : |alpha D n| ≤ 1 := by
  have hh : |(D.value n).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (D.χ.norm_le_one _)
  rw [alpha,abs_div,abs_of_nonneg (sqrt_nonneg _)]
  exact (div_le_one (by positivity)).mpr (hh.trans (Real.one_le_sqrt.mpr (by exact_mod_cast hn)))

theorem factor_bound (D : Twist) {a : Ix} (ha : a ∈ active X) :
    |factorAt X D a| ≤ 1 := by
  rcases a with p|⟨p,r⟩
  · obtain ⟨hp,hl,hu⟩ := single ha
    rw [factorAt,abs_mul]
    apply mul_le_one₀ (alpha_le_one D hp.pos) (abs_nonneg _)
    rw [b₁,abs_of_nonneg (le_min (by linarith) zero_le_one)]
    exact min_le_right _ _
  · obtain ⟨hp,hr,h⟩ := double ha
    rw [factorAt,abs_mul]
    exact mul_le_one₀ (alpha_le_one D (Nat.mul_pos hp.pos hr.pos)) (abs_nonneg _)
      (region_b₂_bound h)

theorem count (hX : 1 < X) : ((active X).card : ℝ) ≤ X^2 := by
  have hh : (active X).card ≤ (Icc 1 ⌊X^2⌋₊).card :=
    card_le_card_of_injOn idx (fun _ ha => mem_Icc.mpr
      ⟨(range_bound hX ha).1,Nat.le_floor (range_bound hX ha).2⟩) (injective X)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hh
  exact (Nat.cast_le.mpr hh).trans (Nat.floor_le (sq_nonneg _))

end DetectorIndex
end QuadraticTwists.Arithmetic.Joint
