import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-!
# Euler products of two-variable squarefree series (§20.3)

Let a, a', c be complex local data at the primes. For squarefree d, e put

  F(d,e) = ∏_{p | de} w_p(d,e),  w_p = c_p if p | d, p | e;  a_p if p | d only;  a'_p if p | e only,

and F(d,e) = 0 if d or e is not squarefree. This is the shape of the
manuscript's coefficient F(d,e)d^{-s}e^{-v} in §20.3 (with a_p = F(p,1)p^{-s},
a'_p = F(1,p)p^{-v}, c_p = F(p,p)p^{-s-v}).

`pair_euler`: if ∑_p (|a_p|+|a'_p|+|c_p|) < ∞, the double series ∑_{d,e} F(d,e)
converges absolutely and has the Euler product

  ∑_{d,e} F(d,e) = ∏_p (1 + a_p + a'_p + c_p)

(as a `HasProd` over the primes, i.e. the finite products over p ∈ S converge
along the filter of finite sets S, and in particular over p < N).

**Method.** Squarefree pairs are encoded injectively by n = d e² (the exponent of p
in n is [p|d] + 2[p|e] ∈ {0,1,2,3}). The pushed-forward function is multiplicative
on coprime arguments, and Mathlib's `EulerProduct.eulerProduct_hasProd` applies.
-/

noncomputable section
namespace QuadraticTwists.Exceptions.PairEuler
open Nat Finset

/-- Squarefree pairs. -/
def SqPair : Type := {x : ℕ × ℕ // Squarefree x.1 ∧ Squarefree x.2}

/-- The code n = d e². -/
def code (x : SqPair) : ℕ := x.1.1 * x.1.2 ^ 2

/-- Local weight of the pair (d,e) at p. -/
def locw (a a' c : ℕ → ℂ) (d e p : ℕ) : ℂ :=
  if p ∣ d then (if p ∣ e then c p else a p) else a' p

/-- The two-variable coefficient F(d,e). -/
def pairF (a a' c : ℕ → ℂ) (d e : ℕ) : ℂ :=
  if Squarefree d ∧ Squarefree e then ∏ p ∈ (d*e).primeFactors, locw a a' c d e p else 0

lemma sq_fact {d : ℕ} (hd : Squarefree d) (p : ℕ) :
    d.factorization p = if p.Prime ∧ p ∣ d then 1 else 0 := by
  have hd0 : d ≠ 0 := hd.ne_zero
  split_ifs with h
  · have h1 := (Nat.squarefree_iff_factorization_le_one hd0).mp hd p
    have h2 := h.1.factorization_pos_of_dvd hd0 h.2
    omega
  · rw [Nat.factorization_eq_zero_iff]; tauto

lemma code_ne_zero (x : SqPair) : code x ≠ 0 :=
  mul_ne_zero x.2.1.ne_zero (pow_ne_zero _ x.2.2.ne_zero)

lemma code_fact (x : SqPair) (p : ℕ) :
    (code x).factorization p = x.1.1.factorization p + 2 * x.1.2.factorization p := by
  unfold code
  rw [Nat.factorization_mul x.2.1.ne_zero (pow_ne_zero _ x.2.2.ne_zero),
    Nat.factorization_pow]
  simp [Finsupp.smul_apply]

lemma fact_le_one {d : ℕ} (hd : Squarefree d) (p : ℕ) : d.factorization p ≤ 1 := by
  rw [sq_fact hd]; split_ifs <;> omega

lemma code_injective : Function.Injective code := by
  intro x y hxy
  have h1 : ∀ p, x.1.1.factorization p = y.1.1.factorization p ∧
      x.1.2.factorization p = y.1.2.factorization p := by
    intro p
    have := congrArg (fun n => n.factorization p) hxy
    simp only [code_fact] at this
    have := fact_le_one x.2.1 p; have := fact_le_one x.2.2 p
    have := fact_le_one y.2.1 p; have := fact_le_one y.2.2 p
    omega
  apply Subtype.ext
  apply Prod.ext
  · exact Nat.eq_of_factorization_eq x.2.1.ne_zero y.2.1.ne_zero fun p => (h1 p).1
  · exact Nat.eq_of_factorization_eq x.2.2.ne_zero y.2.2.ne_zero fun p => (h1 p).2

/-- The pushed-forward function on ℕ. -/
def gfun (a a' c : ℕ → ℂ) : ℕ → ℂ :=
  Function.extend code (fun x : SqPair => pairF a a' c x.1.1 x.1.2) 0

lemma gfun_code (a a' c : ℕ → ℂ) (x : SqPair) :
    gfun a a' c (code x) = pairF a a' c x.1.1 x.1.2 :=
  code_injective.extend_apply _ _ x

lemma gfun_not (a a' c : ℕ → ℂ) {n : ℕ} (hn : ¬ ∃ x, code x = n) : gfun a a' c n = 0 := by
  unfold gfun; rw [Function.extend_apply' _ _ _ hn]; rfl

/-- Multiplicativity of F on coprime pairs. -/
lemma pairF_mul (a a' c : ℕ → ℂ) {d e d' e' : ℕ} (hd : Squarefree d) (he : Squarefree e)
    (hd' : Squarefree d') (he' : Squarefree e') (hco : Nat.Coprime (d*e) (d'*e')) :
    pairF a a' c (d*d') (e*e') = pairF a a' c d e * pairF a a' c d' e' := by
  have cdd : Nat.Coprime d d' :=
    (hco.coprime_dvd_left (dvd_mul_right d e)).coprime_dvd_right (dvd_mul_right d' e')
  have cee : Nat.Coprime e e' :=
    (hco.coprime_dvd_left (dvd_mul_left e d)).coprime_dvd_right (dvd_mul_left e' d')
  have sdd : Squarefree (d*d') := Nat.squarefree_mul_iff.mpr ⟨cdd, hd, hd'⟩
  have see : Squarefree (e*e') := Nat.squarefree_mul_iff.mpr ⟨cee, he, he'⟩
  unfold pairF
  rw [if_pos ⟨sdd, see⟩, if_pos ⟨hd, he⟩, if_pos ⟨hd', he'⟩]
  have hpf : (d*d'*(e*e')).primeFactors = (d*e).primeFactors ∪ (d'*e').primeFactors := by
    rw [show d*d'*(e*e') = (d*e)*(d'*e') by ring]
    exact Nat.Coprime.primeFactors_mul hco
  rw [hpf, prod_union hco.disjoint_primeFactors]
  congr 1
  · apply prod_congr rfl
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpde := Nat.dvd_of_mem_primeFactors hp
    have nd : ¬ p ∣ d'*e' := fun h =>
      hpp.not_dvd_one (by rw [← hco.gcd_eq_one]; exact Nat.dvd_gcd hpde h)
    have nd1 : ¬ p ∣ d' := fun h => nd (dvd_mul_of_dvd_left h _)
    have nd2 : ¬ p ∣ e' := fun h => nd (dvd_mul_of_dvd_right h _)
    simp only [locw, hpp.dvd_mul, nd1, nd2, or_false]
  · apply prod_congr rfl
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpde := Nat.dvd_of_mem_primeFactors hp
    have nd : ¬ p ∣ d*e := fun h =>
      hpp.not_dvd_one (by rw [← hco.gcd_eq_one]; exact Nat.dvd_gcd h hpde)
    have nd1 : ¬ p ∣ d := fun h => nd (dvd_mul_of_dvd_left h _)
    have nd2 : ¬ p ∣ e := fun h => nd (dvd_mul_of_dvd_right h _)
    simp only [locw, hpp.dvd_mul, nd1, nd2, false_or]

/-- If a coprime product is a code, so are both factors. -/
lemma code_split {m n : ℕ} (hmn : Nat.Coprime m n) (x : SqPair) (hx : code x = m * n) :
    ∃ y : SqPair, code y = m := by
  have hm0 : m ≠ 0 := by
    rintro rfl; exact code_ne_zero x (by rw [hx, zero_mul])
  have hn0 : n ≠ 0 := by
    rintro rfl; exact code_ne_zero x (by rw [hx, mul_zero])
  set D := x.1.1; set E := x.1.2
  have hD0 : D ≠ 0 := x.2.1.ne_zero
  have hE0 : E ≠ 0 := x.2.2.ne_zero
  let y : SqPair := ⟨(Nat.gcd D m, Nat.gcd E m),
    x.2.1.squarefree_of_dvd (Nat.gcd_dvd_left _ _),
    x.2.2.squarefree_of_dvd (Nat.gcd_dvd_left _ _)⟩
  refine ⟨y, ?_⟩
  apply Nat.eq_of_factorization_eq (code_ne_zero y) hm0
  intro p
  rw [code_fact]
  show (Nat.gcd D m).factorization p + 2 * (Nat.gcd E m).factorization p = m.factorization p
  rw [Nat.factorization_gcd hD0 hm0, Nat.factorization_gcd hE0 hm0]
  simp only [Finsupp.inf_apply]
  have hcx := code_fact x p
  rw [hx, Nat.factorization_mul hm0 hn0, Finsupp.add_apply] at hcx
  have hdis : m.factorization p = 0 ∨ n.factorization p = 0 := by
    by_contra h
    push_neg at h
    have h1 : p ∈ m.factorization.support := Finsupp.mem_support_iff.mpr h.1
    have h2 : p ∈ n.factorization.support := Finsupp.mem_support_iff.mpr h.2
    rw [Nat.support_factorization] at h1 h2
    exact (Finset.disjoint_left.mp hmn.disjoint_primeFactors) h1 h2
  change m.factorization p + n.factorization p = D.factorization p + 2 * E.factorization p at hcx
  change min (D.factorization p) (m.factorization p) +
    2 * min (E.factorization p) (m.factorization p) = m.factorization p
  rcases hdis with h | h <;> omega

lemma gfun_mul (a a' c : ℕ → ℂ) {m n : ℕ} (hmn : Nat.Coprime m n) :
    gfun a a' c (m * n) = gfun a a' c m * gfun a a' c n := by
  by_cases hm : ∃ y, code y = m
  · by_cases hn : ∃ z, code z = n
    · obtain ⟨y, rfl⟩ := hm
      obtain ⟨z, rfl⟩ := hn
      have hdm : y.1.1 * y.1.2 ∣ code y := ⟨y.1.2, by unfold code; ring⟩
      have hdn : z.1.1 * z.1.2 ∣ code z := ⟨z.1.2, by unfold code; ring⟩
      have hco : Nat.Coprime (y.1.1 * y.1.2) (z.1.1 * z.1.2) :=
        (hmn.coprime_dvd_left hdm).coprime_dvd_right hdn
      have cdd : Nat.Coprime y.1.1 z.1.1 :=
        (hco.coprime_dvd_left (dvd_mul_right _ _)).coprime_dvd_right (dvd_mul_right _ _)
      have cee : Nat.Coprime y.1.2 z.1.2 :=
        (hco.coprime_dvd_left (dvd_mul_left _ _)).coprime_dvd_right (dvd_mul_left _ _)
      let w : SqPair := ⟨(y.1.1 * z.1.1, y.1.2 * z.1.2),
        Nat.squarefree_mul_iff.mpr ⟨cdd, y.2.1, z.2.1⟩,
        Nat.squarefree_mul_iff.mpr ⟨cee, y.2.2, z.2.2⟩⟩
      have hw : code w = code y * code z := by
        show y.1.1 * z.1.1 * (y.1.2 * z.1.2)^2 = y.1.1 * y.1.2^2 * (z.1.1 * z.1.2^2); ring
      rw [← hw, gfun_code, gfun_code, gfun_code]
      exact pairF_mul a a' c y.2.1 y.2.2 z.2.1 z.2.2 hco
    · rw [gfun_not a a' c hn, mul_zero]
      apply gfun_not
      rintro ⟨x, hx⟩
      exact hn (code_split hmn.symm x (by rw [hx, mul_comm]))
  · rw [gfun_not a a' c hm, zero_mul]
    apply gfun_not
    rintro ⟨x, hx⟩
    exact hm (code_split hmn x hx)

lemma gfun_one (a a' c : ℕ → ℂ) : gfun a a' c 1 = 1 := by
  let x : SqPair := ⟨(1,1), squarefree_one, squarefree_one⟩
  have : code x = 1 := rfl
  rw [← this, gfun_code]
  simp [pairF, x]

lemma gfun_zero (a a' c : ℕ → ℂ) : gfun a a' c 0 = 0 :=
  gfun_not a a' c fun ⟨x, hx⟩ => code_ne_zero x hx

/-- Values at prime powers. -/
lemma gfun_prime_pow (a a' c : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    gfun a a' c (p^k) = if k = 0 then 1 else if k = 1 then a p else if k = 2 then a' p
      else if k = 3 then c p else 0 := by
  have sp : Squarefree p := hp.squarefree
  have pd : p ∣ p := dvd_rfl
  have np1 : ¬ p ∣ 1 := hp.not_dvd_one
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with h | h | h | h | h
  · subst h; simp [gfun_one]
  · subst h
    let x : SqPair := ⟨(p,1), sp, squarefree_one⟩
    have : code x = p^1 := by simp [code, x]
    rw [← this, gfun_code]
    simp [pairF, x, sp, locw, hp.primeFactors, np1, hp.ne_one]
  · subst h
    let x : SqPair := ⟨(1,p), squarefree_one, sp⟩
    have : code x = p^2 := by simp [code, x]
    rw [← this, gfun_code]
    simp [pairF, x, sp, locw, hp.primeFactors, np1, hp.ne_one]
  · subst h
    let x : SqPair := ⟨(p,p), sp, sp⟩
    have : code x = p^3 := by simp only [code, x]; ring
    rw [← this, gfun_code]
    have hpf : (p*p).primeFactors = {p} := by
      rw [← pow_two, Nat.primeFactors_pow _ two_ne_zero, hp.primeFactors]
    simp [pairF, x, sp, locw, hpf]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    apply gfun_not
    rintro ⟨x, hx⟩
    have := code_fact x p
    rw [hx, Nat.factorization_pow] at this
    simp only [Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one] at this
    have := fact_le_one x.2.1 p; have := fact_le_one x.2.2 p
    omega

lemma gfun_local (a a' c : ℕ → ℂ) {p : ℕ} (hp : p.Prime) :
    ∑' k, gfun a a' c (p^k) = 1 + a p + a' p + c p := by
  rw [tsum_eq_sum (s := range 4)]
  · simp [Finset.sum_range_succ, gfun_prime_pow a a' c hp]
  · intro k hk
    simp only [mem_range, not_lt] at hk
    rw [gfun_prime_pow a a' c hp]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-! ### Norms -/

/-- ‖F‖ is the coefficient for the data ‖a‖, ‖a'‖, ‖c‖ (as complex numbers). -/
lemma norm_pairF (a a' c : ℕ → ℂ) (d e : ℕ) :
    (‖pairF a a' c d e‖ : ℂ) =
      pairF (fun p => (‖a p‖:ℂ)) (fun p => (‖a' p‖:ℂ)) (fun p => (‖c p‖:ℂ)) d e := by
  unfold pairF
  split_ifs
  · rw [norm_prod]; push_cast
    apply prod_congr rfl; intro p _
    unfold locw; split_ifs <;> rfl
  · simp

lemma norm_gfun (a a' c : ℕ → ℂ) (n : ℕ) :
    (‖gfun a a' c n‖ : ℂ) =
      gfun (fun p => (‖a p‖:ℂ)) (fun p => (‖a' p‖:ℂ)) (fun p => (‖c p‖:ℂ)) n := by
  by_cases h : ∃ x, code x = n
  · obtain ⟨x, rfl⟩ := h
    rw [gfun_code, gfun_code, norm_pairF]
  · rw [gfun_not _ _ _ h, gfun_not _ _ _ h, norm_zero, Complex.ofReal_zero]

/-- Summability of ‖g‖ from summability of the local data. -/
theorem gfun_summable (a a' c : ℕ → ℂ)
    (hs : Summable fun p : Nat.Primes => ‖a p‖ + ‖a' p‖ + ‖c p‖) :
    Summable fun n => ‖gfun a a' c n‖ := by
  -- the real multiplicative function ‖g‖
  set G : ℕ → ℝ := fun n => ‖gfun a a' c n‖
  have hG : ∀ n, (G n : ℂ) = gfun (fun p => (‖a p‖:ℂ)) (fun p => (‖a' p‖:ℂ))
      (fun p => (‖c p‖:ℂ)) n := norm_gfun a a' c
  have hG1 : G 1 = 1 := by simp [G, gfun_one]
  have hGmul : ∀ {m n}, Nat.Coprime m n → G (m*n) = G m * G n := by
    intro m n h; simp only [G, gfun_mul a a' c h, norm_mul]
  have hGp : ∀ {p : ℕ}, p.Prime → ∀ k, G (p^k) = if k = 0 then 1 else if k = 1 then ‖a p‖
      else if k = 2 then ‖a' p‖ else if k = 3 then ‖c p‖ else 0 := by
    intro p hp k
    simp only [G, gfun_prime_pow a a' c hp]
    split_ifs <;> simp
  have hsum_p : ∀ {p : ℕ}, p.Prime → Summable (fun k : ℕ => ‖G (p^k)‖) := by
    intro p hp
    apply summable_of_ne_finset_zero (s := range 4)
    intro k hk
    simp only [mem_range, not_lt] at hk
    rw [hGp hp, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      norm_zero]
  have hloc : ∀ {p : ℕ}, p.Prime → ∑' k, G (p^k) = 1 + (‖a p‖ + ‖a' p‖ + ‖c p‖) := by
    intro p hp
    rw [tsum_eq_sum (s := range 4)]
    · simp [Finset.sum_range_succ, hGp hp]; ring
    · intro k hk
      simp only [mem_range, not_lt] at hk
      rw [hGp hp, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  set B := Real.exp (∑' p : Nat.Primes, (‖a p‖ + ‖a' p‖ + ‖c p‖))
  refine summable_of_sum_le (c := B) (fun n => norm_nonneg _) fun u => ?_
  -- u ⊆ factored numbers of s
  set s := range (u.sup id + 1)
  obtain ⟨hsumS, hhas⟩ :=
    EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum hG1 hGmul hsum_p s
  have hGnn : ∀ n, 0 ≤ G n := fun n => norm_nonneg _
  have hsumS' : Summable fun m : Nat.factoredNumbers s => G m :=
    hsumS.congr fun m => Real.norm_of_nonneg (hGnn _)
  have hu : ∑ n ∈ u, G n = ∑ n ∈ u.subtype (· ∈ Nat.factoredNumbers s), G n := by
    rw [Finset.sum_subtype_eq_sum_filter]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hnot
    simp only [Finset.mem_filter, not_and] at hnot
    have : n ∉ Nat.factoredNumbers s := hnot hn
    have hn0 : n = 0 := by
      by_contra h0
      apply this
      rw [Nat.mem_factoredNumbers]
      refine ⟨h0, fun p hp => ?_⟩
      have hle : p ≤ n := Nat.le_of_mem_primeFactorsList hp
      have : n ≤ u.sup id := Finset.le_sup (f := id) hn
      simp only [s, mem_range]; omega
    subst hn0; simp [G, gfun_zero]
  rw [hu]
  calc ∑ n ∈ u.subtype (· ∈ Nat.factoredNumbers s), G n
      ≤ ∑' m : Nat.factoredNumbers s, G m :=
        hsumS'.sum_le_tsum _ (fun m _ => hGnn m)
    _ = ∏ p ∈ s with p.Prime, ∑' k, G (p^k) := hhas.tsum_eq
    _ = ∏ p ∈ s with p.Prime, (1 + (‖a p‖ + ‖a' p‖ + ‖c p‖)) := by
        apply prod_congr rfl; intro p hp; exact hloc (Finset.mem_filter.mp hp).2
    _ ≤ ∏ p ∈ s with p.Prime, Real.exp (‖a p‖ + ‖a' p‖ + ‖c p‖) := by
        apply prod_le_prod (fun _ _ => by positivity)
        intro p _; linarith [Real.add_one_le_exp (‖a p‖ + ‖a' p‖ + ‖c p‖)]
    _ = Real.exp (∑ p ∈ s with p.Prime, (‖a p‖ + ‖a' p‖ + ‖c p‖)) := (Real.exp_sum _ _).symm
    _ ≤ B := by
        apply Real.exp_le_exp.mpr
        have := hs.sum_le_tsum ((s.filter Nat.Prime).subtype Nat.Prime) (fun _ _ => by positivity)
        have e := Finset.sum_subtype_eq_sum_filter (s := s.filter Nat.Prime) (p := Nat.Prime)
          (fun p => ‖a p‖ + ‖a' p‖ + ‖c p‖)
        rw [Finset.filter_filter] at e
        simp only [and_self] at e
        rw [← e]; exact this

/-! ### The double series and its Euler product -/

/-- Absolute convergence of the pair series. -/
theorem pairF_summable (a a' c : ℕ → ℂ)
    (hs : Summable fun p : Nat.Primes => ‖a p‖ + ‖a' p‖ + ‖c p‖) :
    Summable fun x : ℕ × ℕ => ‖pairF a a' c x.1 x.2‖ := by
  have hg := (gfun_summable a a' c hs).comp_injective code_injective
  have hsub : Summable fun x : SqPair => ‖pairF a a' c x.1.1 x.1.2‖ :=
    hg.congr fun x => by simp [Function.comp, gfun_code]
  -- extend by zero off the squarefree pairs
  have hz : ∀ x : ℕ × ℕ, x ∉ Set.range (Subtype.val : SqPair → ℕ × ℕ) →
      ‖pairF a a' c x.1 x.2‖ = 0 := by
    intro x hx
    have : ¬ (Squarefree x.1 ∧ Squarefree x.2) := fun h => hx ⟨⟨x, h⟩, rfl⟩
    simp [pairF, this]
  exact (Function.Injective.summable_iff Subtype.val_injective hz).mp hsub

/-- **Euler product of the pair series.** -/
theorem pair_euler (a a' c : ℕ → ℂ)
    (hs : Summable fun p : Nat.Primes => ‖a p‖ + ‖a' p‖ + ‖c p‖) :
    HasProd (fun p : Nat.Primes => 1 + a p + a' p + c p)
      (∑' x : ℕ × ℕ, pairF a a' c x.1 x.2) := by
  have hE := EulerProduct.eulerProduct_hasProd (gfun_one a a' c) (gfun_mul a a' c)
    (gfun_summable a a' c hs) (gfun_zero a a' c)
  have hloc : (fun p : Nat.Primes => ∑' k, gfun a a' c ((p:ℕ)^k)) =
      fun p : Nat.Primes => 1 + a p + a' p + c p := by
    funext p; exact gfun_local a a' c p.2
  rw [hloc] at hE
  convert hE using 1
  have hz : ∀ x : ℕ × ℕ, x ∉ Set.range (Subtype.val : SqPair → ℕ × ℕ) →
      pairF a a' c x.1 x.2 = 0 := by
    intro x hx
    have : ¬ (Squarefree x.1 ∧ Squarefree x.2) := fun h => hx ⟨⟨x, h⟩, rfl⟩
    simp [pairF, this]
  have hs1 : Function.support (fun x : ℕ × ℕ => pairF a a' c x.1 x.2) ⊆
      Set.range (Subtype.val : SqPair → ℕ × ℕ) := by
    intro x hx; by_contra h; exact hx (hz x h)
  have hs2 : Function.support (gfun a a' c) ⊆ Set.range code := by
    intro n hn; by_contra h; exact hn (gfun_not a a' c h)
  rw [← Function.Injective.tsum_eq Subtype.val_injective hs1,
    ← Function.Injective.tsum_eq code_injective hs2]
  simp only [gfun_code]
  rfl

end QuadraticTwists.Exceptions.PairEuler
