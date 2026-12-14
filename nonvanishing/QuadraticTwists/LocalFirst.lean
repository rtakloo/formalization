import QuadraticTwists.SecondStart

/-!
# The first harmonic moment with the local correction in §§10 and 12

For the first moment the trace main term is unchanged by each inserted
local factor away from the Hecke index. The exact discrepancy recurrence
retains the ramified case, in which the multiplier of λ(p) vanishes.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve

open TraceError Finset

theorem local_hecke (H : SecondStart.Hecke) (F : Population) (i : Fin F.d)
    {p r : ℕ} (hp : Nat.Prime p) (hr : 0 < r) (hc : ¬p ∣ r) :
    eigen F i p * eigen F i r = eigen F i (p*r) := by
  rw [H F i p r hp.pos hr,hp.divisors,sum_insert (by simp [hp.ne_one.symm])]
  simp [hc]

def localGap (J : Instance) (P : Finset ℕ) (r : ℕ) :=
  mean J.F (fun i => test J P i * eigen J.F i r * central J i) - 2 * alpha J.D r

theorem localGap_empty (J : Instance) (r : ℕ) :
    localGap J ∅ r = firstError J r := by
  simp [localGap,test,firstError,firstMain,alpha,mul_div_assoc]

/-- Each insertion uses only the two error terms at r and pr.
The two new copies of α(p)² in the main term cancel exactly. -/
theorem localGap_insert (J : Instance) (H : SecondStart.Hecke) {P : Finset ℕ}
    {p r : ℕ} (hn : p ∉ P) (hp : Nat.Prime p) (hr : 0 < r) (hc : ¬p ∣ r) :
    localGap J (insert p P) r =
      (1 + alpha J.D p ^ 2) * localGap J P r - alpha J.D p * localGap J P (p*r) := by
  have ht (i : Fin J.F.d) : test J (insert p P) i =
      (1 - alpha J.D p * eigen J.F i p + alpha J.D p ^ 2) * test J P i := by
    rw [test,prod_insert hn]; rfl
  have he : mean J.F (fun i => test J (insert p P) i * eigen J.F i r * central J i) =
      (1 + alpha J.D p ^ 2) * mean J.F (fun i => test J P i * eigen J.F i r * central J i)
      - alpha J.D p * mean J.F (fun i => test J P i * eigen J.F i (p*r) * central J i) := by
    unfold mean
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [ht,← local_hecke H J.F i hp hr hc]
    ring
  unfold localGap
  rw [he,SecondStart.alpha_mul]
  ring

def localCost (D : Twist) (P : Finset ℕ) :=
  ∏ p ∈ P, (1 + alpha D p ^ 2 + |alpha D p|)

theorem localCost_le (D : Twist) (P : Finset ℕ) : localCost D P ≤ (3:ℝ)^P.card := by
  rw [localCost,← prod_const]
  apply prod_le_prod (fun _ _ => by positivity)
  intro p _
  have h := FirstMoment.character D p
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,one_pow] at h2
  linarith only [h,h2]

/-- A bound supported only on the products with subsets of P.
The individual local cost equals 1 at every prime dividing the conductor. -/
theorem local_first_tight (J : Instance) (H : SecondStart.Hecke) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (r : ℕ) (hr : 0 < r) (hc : ∀ p ∈ P, ¬p ∣ r)
    {E : ℝ} (h : ∀ S : Finset ℕ, S ⊆ P → |firstError J (r * ∏ p ∈ S, p)| ≤ E) :
    |localGap J P r| ≤ localCost J.D P * E := by
  induction P using Finset.induction_on generalizing r with
  | empty =>
    simpa [localGap_empty,localCost] using h ∅ (Subset.refl _)
  | @insert p P hn ih =>
    have ps : P ⊆ insert p P := subset_insert _ _
    have pp := hp p (mem_insert_self p P)
    have cp := hc p (mem_insert_self p P)
    have hpr : ∀ q ∈ P, Nat.Prime q := fun q hq => hp q (ps hq)
    have hco : ∀ q ∈ P, ¬q ∣ (p*r) := by
      intro q hq he
      rcases (hpr q hq).dvd_mul.mp he with eq|eq
      · rcases (Nat.dvd_prime pp).mp eq with h1|h2
        · exact (hpr q hq).ne_one h1
        · exact hn (h2 ▸ hq)
      · exact hc q (ps hq) eq
    have hu := ih hpr r hr (fun q hq => hc q (ps hq)) (fun S hs => h S (hs.trans ps))
    have hv := ih hpr (p*r) (Nat.mul_pos pp.pos hr) hco (by
      intro S hs
      have he := h (insert p S) (insert_subset_insert p hs)
      rw [prod_insert (show p ∉ S from fun h => hn (hs h)),← mul_assoc,mul_comm r p] at he
      exact he)
    rw [localGap_insert J H hn pp hr cp]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos (show 0 < 1+alpha J.D p^2 by positivity)]
    apply (add_le_add (mul_le_mul_of_nonneg_left hu (by positivity))
      (mul_le_mul_of_nonneg_left hv (abs_nonneg _))).trans_eq
    rw [localCost,localCost,prod_insert hn]
    ring

theorem local_first (J : Instance) (H : SecondStart.Hecke) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (r : ℕ) (hr : 0 < r) (hc : ∀ p ∈ P, ¬p ∣ r)
    {E : ℝ} (he : 0 ≤ E)
    (h : ∀ n : ℕ, 0 < n → n ≤ r * ∏ p ∈ P, p → |firstError J n| ≤ E) :
    |mean J.F (fun i => test J P i * eigen J.F i r * central J i) - 2 * alpha J.D r| ≤
      (3:ℝ)^P.card * E := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (localCost_le J.D P) he)
  apply local_first_tight J H P hp r hr hc
  intro S hs
  apply h _ (Nat.mul_pos hr (prod_pos (fun p hp' => (hp p (hs hp')).pos)))
  exact Nat.mul_le_mul_left _ (prod_le_prod_of_subset_of_one_le' hs fun p hp' _ => (hp p hp').pos)


/-- The main term after allowing the Hecke index to share primes with P. -/
def testedMain (D : Twist) (P : Finset ℕ) (r : ℕ) :=
  if ∀ p ∈ P, ¬p ∣ r then 2*alpha D r else 0

def testedError (J : Instance) (P : Finset ℕ) (r : ℕ) :=
  mean J.F (fun i => test J P i * eigen J.F i r * central J i) - testedMain J.D P r

theorem prime_not_in (P : Finset ℕ) {p : ℕ} (hn : p ∉ P) (h : Nat.Prime p)
    (hP : ∀ q ∈ P, Nat.Prime q) (r : ℕ) :
    (∀ q ∈ P, ¬q ∣ p*r) ↔ (∀ q ∈ P, ¬q ∣ r) := by
  constructor
  · intro he q hq hqr; exact he q hq (dvd_mul_of_dvd_right hqr p)
  · intro he q hq hd
    rcases (hP q hq).dvd_mul.mp hd with ha|ha
    · rcases (Nat.dvd_prime h).mp ha with h1|h2
      · exact (hP q hq).ne_one h1
      · exact hn (h2 ▸ hq)
    · exact he q hq ha

theorem testedMain_insert (D : Twist) {P : Finset ℕ} {p : ℕ} (hn : p ∉ P)
    (hp : Nat.Prime p) (hP : ∀ q ∈ P, Nat.Prime q) (r : ℕ) :
    testedMain D (insert p P) r =
      (1+alpha D p^2)*testedMain D P r - alpha D p *
        (testedMain D P (p*r) + if p ∣ r then testedMain D P (r/p) else 0) := by
  simp only [testedMain,Finset.forall_mem_insert,prime_not_in P hn hp hP]
  by_cases hd : p ∣ r
  · have he := prime_not_in P hn hp hP (r/p)
    rw [Nat.mul_div_cancel' hd] at he
    have ha := SecondStart.alpha_mul D p (r/p)
    rw [Nat.mul_div_cancel' hd] at ha
    simp only [hd,not_true_eq_false,false_and,if_false,if_true,← he]
    split
    · rw [SecondStart.alpha_mul,ha]; ring
    · ring
  · simp only [hd,not_false_eq_true,true_and,if_false,add_zero,SecondStart.alpha_mul]
    split <;> ring

theorem testedError_insert (J : Instance) (H : SecondStart.Hecke)
    {P : Finset ℕ} {p r : ℕ} (hn : p ∉ P) (hp : Nat.Prime p)
    (hP : ∀ q ∈ P, Nat.Prime q) (hr : 0 < r) :
    testedError J (insert p P) r =
      (1+alpha J.D p^2)*testedError J P r - alpha J.D p *
        (testedError J P (p*r) + if p ∣ r then testedError J P (r/p) else 0) := by
  have ht (i : Fin J.F.d) : test J (insert p P) i =
      (1 - alpha J.D p * eigen J.F i p + alpha J.D p ^ 2) * test J P i := by
    rw [test,prod_insert hn]; rfl
  have hm (i : Fin J.F.d) : eigen J.F i p * eigen J.F i r =
      eigen J.F i (p*r) + if p ∣ r then eigen J.F i (r/p) else 0 := by
    rw [H _ _ _ _ hp.pos hr,hp.divisors,sum_insert (by simp [hp.ne_one.symm])]
    simp [Nat.div_self hp.pos]
  have he : mean J.F (fun i => test J (insert p P) i * eigen J.F i r * central J i) =
      (1 + alpha J.D p ^ 2) * mean J.F (fun i => test J P i * eigen J.F i r * central J i)
      - alpha J.D p * (mean J.F (fun i => test J P i * eigen J.F i (p*r) * central J i) +
        if p ∣ r then mean J.F (fun i => test J P i * eigen J.F i (r/p) * central J i) else 0) := by
    unfold mean
    by_cases hd : p ∣ r
    · simp only [if_pos hd] at hm ⊢
      rw [← sum_add_distrib,mul_sum,mul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [ht,show eigen J.F i (p*r) = eigen J.F i p * eigen J.F i r - eigen J.F i (r/p)
        by linarith only [hm i]]
      ring
    · simp only [if_neg hd,add_zero] at hm ⊢
      rw [mul_sum,mul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [ht,← hm]
      ring
  unfold testedError
  rw [he,testedMain_insert J.D hn hp hP]
  split <;> ring


/-- For overlapping supports the main term vanishes and one extra
error from the Hecke divisor p enters at each such insertion. -/
theorem local_first_all (J : Instance) (H : SecondStart.Hecke) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (r : ℕ) (hr : 0 < r)
    {E : ℝ} (he : 0 ≤ E)
    (h : ∀ n : ℕ, 0 < n → n ≤ r * ∏ p ∈ P, p → |firstError J n| ≤ E) :
    |testedError J P r| ≤ (4:ℝ)^P.card * E := by
  induction P using Finset.induction_on generalizing r with
  | empty =>
    have hh := h r hr (by simp)
    simpa [testedError,testedMain,test,firstError,firstMain,alpha,mul_div_assoc] using hh
  | @insert p P hn ih =>
    have ps : P ⊆ insert p P := subset_insert _ _
    have pp := hp p (mem_insert_self p P)
    have hpr : ∀ q ∈ P, Nat.Prime q := fun q hq => hp q (ps hq)
    have hp' : r ≤ p*r := le_mul_of_one_le_left (by omega) pp.pos
    let L := (4:ℝ)^P.card * E
    have pl : 0 ≤ L := by unfold L; positivity
    have hsub (t : ℕ) (ht : 0 < t) (hl : t ≤ p*r) : |testedError J P t| ≤ L := by
      apply ih hpr t ht
      intro n hn' nh
      apply h n hn'
      rw [prod_insert hn,← mul_assoc,mul_comm r p]
      exact nh.trans (Nat.mul_le_mul_right _ hl)
    have htail : |if p ∣ r then testedError J P (r/p) else 0| ≤ L := by
      split
      next hd =>
        exact hsub _ (Nat.div_pos (Nat.le_of_dvd hr hd) pp.pos) ((Nat.div_le_self _ _).trans hp')
      next => simpa using pl
    have ha := FirstMoment.character J.D p
    have h2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs,one_pow] at h2
    rw [testedError_insert J H hn pp hpr hr,card_insert_of_not_mem hn,pow_succ' (4:ℝ)]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos (show 0 < 1+alpha J.D p^2 by positivity)]
    have hs := (abs_add_le _ _).trans
      (add_le_add (hsub (p*r) (Nat.mul_pos pp.pos hr) le_rfl) htail)
    apply (add_le_add (mul_le_mul (show 1+alpha J.D p^2 ≤ 2 by linarith only [h2])
      (hsub r hr hp') (abs_nonneg _) (by norm_num))
      (mul_le_mul ha hs (abs_nonneg _) zero_le_one)).trans_eq
    unfold L;ring

/-- A uniform first moment for arbitrary local Hecke indices. Both the
constant and the threshold are chosen before the weight, character,
finite prime set and index. -/
theorem uniform_tested {η A : ℝ} (hη : 0 < η) (hA : 0 < A)
    (H : FirstMoment.External) (hh : SecondStart.Hecke) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → sign J.F J.D = 1 →
      ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) → ∀ r : ℕ, 0 < r →
      (J.D.q:ℝ)*(↑(r * ∏ p ∈ P, p) : ℝ) ≤ K J ^ (1-η) →
      |testedError J P r| ≤ (4:ℝ)^P.card * (C * K J ^ (-A)) := by
  obtain ⟨C,K₀,hc,hu⟩ := FirstMoment.uniform hη hA H
  refine ⟨C,K₀,hc,?_⟩
  intro J hj hs P hp r hr h
  have hk := zero_lt_one.trans (weight_gt J)
  apply local_first_all J hh P hp r hr (by positivity)
  intro n hn hnr
  exact hu J hj n ⟨hs,hn,(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnr)
    (Nat.cast_nonneg _)).trans h⟩

end QuadraticTwists.Arithmetic.Sieve

