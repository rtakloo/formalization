import QuadraticTwists.Harmonic
import QuadraticTwists.PrimeSum
import Mathlib.Data.Nat.Factorization.Basic

/-! # From the finite Euler product to the actual squarefree normalizer
All valuations in this file are Nat.factorization. The prime list includes
every forbidden prime, even when it exceeds the mollifier cutoff.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace QuadraticTwists.Arithmetic.HarmonicBox
open Sieve

def places (B : Sieve.Box) := primes B.X ∪ forbidden B.J B.P
def p (B : Sieve.Box) (j : ↥(places B)) : ℝ := j.val
def bad (B : Sieve.Box) (j : ↥(places B)) := j.val ∈ forbidden B.J B.P

def encode (s : Finset ℕ) (r : ↥s → ℕ) := ∏ i, i.val ^ r i

variable {s : Finset ℕ} (h : ∀ q ∈ s, Nat.Prime q)
include h

theorem positive (r : ↥s → ℕ) : 0 < encode s r :=
  prod_pos fun i _ => pow_pos (h _ i.property).pos _

theorem inside (r : ↥s → ℕ) (i : ↥s) :
    (encode s r).factorization i.val = r i := by
  rw [encode,Nat.factorization_prod (fun j _ => pow_ne_zero _ (h _ j.property).ne_zero),
      Finsupp.finset_sum_apply,Finset.sum_eq_single i]
  · rw [(h _ i.property).factorization_pow,Finsupp.single_eq_same]
  · intro j _ hj
    rw [(h _ j.property).factorization_pow,Finsupp.single_eq_of_ne]
    exact fun h' => hj (Subtype.ext h')
  · simp

theorem outside (r : ↥s → ℕ) {q : ℕ} (hq : q ∉ s) :
    (encode s r).factorization q = 0 := by
  rw [encode,Nat.factorization_prod (fun j _ => pow_ne_zero _ (h _ j.property).ne_zero),
      Finsupp.finset_sum_apply]
  apply sum_eq_zero
  intro j _
  rw [(h _ j.property).factorization_pow,Finsupp.single_eq_of_ne]
  exact fun h' => hq (h' ▸ j.property)

theorem divides (r : ↥s → ℕ) (n : ℕ) (hn : 0 < n) :
    encode s r ∣ n ↔ ∀ i : ↥s, r i ≤ n.factorization i.val := by
  rw [← Nat.factorization_le_iff_dvd (positive h r).ne' hn.ne',Finsupp.le_def]
  constructor
  · intro hh i
    simpa only [inside h r i] using hh i.val
  · intro hh q
    by_cases hq : q ∈ s
    · simpa only [inside h r (⟨q,hq⟩ : ↥s)] using hh ⟨q,hq⟩
    simp [outside h r hq]

omit h

theorem in_support (B : Sieve.Box) : ∀ q ∈ B.support, Nat.Prime q :=
  fun _ hq => (mem_filter.mp (mem_sdiff.mp hq).1).2

theorem in_places (B : Sieve.Box) (hp : ∀ q ∈ B.P, Nat.Prime q) :
    ∀ q ∈ places B, Nat.Prime q := by
  intro q hq
  rcases mem_union.mp hq with ha|ha
  · exact (mem_filter.mp ha).2
  rcases mem_union.mp ha with hb|hb
  · exact hp _ hb
  exact (mem_filter.mp (mem_filter.mp hb).1).2


variable (B : Sieve.Box)

/-- The product of all forbidden local factors does not depend on the
upper cutoff, even if some conductor prime lies outside the cut. -/
theorem c_eq : Harmonic.c (p B) (bad B) = B.c := by
  unfold Harmonic.c Sieve.Box.c Sieve.factor
  let F := forbidden B.J B.P
  let f := fun j : ℕ => if j ∈ F then (1:ℝ)-1/(j:ℝ) else 1
  have he : ∏ i : ↥(places B), f i.val = ∏ i ∈ places B, f i :=
    prod_coe_sort _ _
  refine Eq.trans ?_ (he.trans ?_)
  · apply prod_congr rfl
    intro i _
    by_cases hi : bad B i
    · rw [if_pos hi]; exact (if_pos (show i.val ∈ F from hi)).symm
    · rw [if_neg hi]; exact (if_neg (show i.val ∉ F from hi)).symm
  unfold f
  rw [← prod_filter]
  have he' : (places B).filter (· ∈ F) = F := by
    ext i
    simp only [mem_filter,places,mem_union,F]
    tauto
  rw [he']

theorem logs :
    (∑ j : ↥(places B), if bad B j then log (p B j) else 0) =
    ∑ q ∈ forbidden B.J B.P, Real.log (q:ℝ) := by
  let F := forbidden B.J B.P
  let f := fun j : ℕ => if j ∈ F then log (j:ℝ) else 0
  have he : ∑ i : ↥(places B), f i.val = ∑ i ∈ places B, f i :=
    sum_coe_sort _ _
  refine Eq.trans ?_ (he.trans ?_)
  · apply sum_congr rfl
    intro i _
    by_cases hi : bad B i
    · rw [if_pos hi]; exact (if_pos (show i.val ∈ F from hi)).symm
    · rw [if_neg hi]; exact (if_neg (show i.val ∉ F from hi)).symm
  unfold f
  rw [← sum_filter]
  have he' : (places B).filter (· ∈ F) = F := by
    ext i
    simp only [mem_filter,places,mem_union,F]
    tauto
  rw [he']

def ix (d : Squarefree.Divisor B.Place) : ℕ :=
  encode B.support (fun j => if d j then 1 else 0)

theorem ix_cast (d : Squarefree.Divisor B.Place) :
    (ix B d : ℝ) = Squarefree.index B.p d := by
  rw [ix,encode,Nat.cast_prod]
  apply prod_congr rfl
  intro j _
  unfold Sieve.Box.p
  cases h : d j <;> simp

theorem ix_pos (d : Squarefree.Divisor B.Place) : 0 < ix B d :=
  positive (in_support B) _

theorem ix_val (d : Squarefree.Divisor B.Place) (j : B.Place) :
    (ix B d).factorization j.val = if d j then 1 else 0 :=
  inside (in_support B) _ _

theorem ix_inj : Function.Injective (ix B) := by
  intro d e he
  funext j
  have h := ix_val B d j
  rw [he,ix_val] at h
  cases hd : d j <;> cases hg : e j <;> simp [hd,hg] at h ⊢

def val (n : ℕ) (j : ↥(places B)) := n.factorization j.val

def num (n : ℕ) := ∏ j : ↥(places B), Harmonic.localWeight (p B j) (bad B j) (val B n j)
def term (n : ℕ) := num B n / n

theorem support_le : B.support ⊆ places B :=
  fun _ hi => mem_union_left _ (mem_sdiff.mp hi).1

theorem gap {q : ℕ} (hq : q ∈ places B) (hn : q ∉ B.support) :
    q ∈ forbidden B.J B.P := by
  rcases mem_union.mp hq with hp|hp
  · exact by_contra fun hf => hn (mem_sdiff.mpr ⟨hp,hf⟩)
  exact hp

/-- Evaluation on every Boolean divisor, before applying a size cutoff. -/
theorem term_ix (d : Squarefree.Divisor B.Place) :
    term B (ix B d) = Squarefree.weight B.p d := by
  let f := fun q : ℕ => Harmonic.localWeight q
    (q ∈ forbidden B.J B.P) ((ix B d).factorization q)
  have he : num B (ix B d) = ∏ q ∈ places B, f q := prod_coe_sort (places B) f
  have hsub : ∏ q ∈ B.support, f q = ∏ q ∈ places B, f q := by
    apply prod_subset (support_le B)
    intro q _ hn
    have hz : (ix B d).factorization q = 0 := outside (in_support B) _ hn
    simp [f,hz,Harmonic.localWeight]
  have hpos : (ix B d:ℝ) ≠ 0 := by exact_mod_cast (ix_pos B d).ne'
  rw [term,div_eq_iff hpos,he,← hsub,← prod_coe_sort B.support f,ix_cast]
  unfold Squarefree.weight Squarefree.index
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  have hj := B.prime_gt j
  have hf := (mem_sdiff.mp j.property).2
  unfold f
  rw [ix_val]
  cases hd : d j <;> simp [Harmonic.localWeight,Squarefree.mass,Sieve.Box.p,hf]
  ring


/-- A nonzero summand forces the squarefree support. This is also the
surjectivity statement needed for a sum whose indexing set includes
integers with zero weight. -/
theorem preimage {n : ℕ} (hn : 0 < n) (hnX : (n:ℝ) ≤ B.X) (ht : term B n ≠ 0) :
    ∃ d, ix B d = n := by
  have hv (q : ℕ) (hq : q ∈ places B) :
      n.factorization q ≤ 1 ∧ (q ∉ B.support → n.factorization q = 0) := by
    have hloc : Harmonic.localWeight (q:ℝ) (q ∈ forbidden B.J B.P) (n.factorization q) ≠ 0 := by
      intro hq0
      have he : num B n = 0 := prod_eq_zero (mem_univ (⟨q,hq⟩ : ↥(places B))) hq0
      exact ht (by rw [term,he,zero_div])
    by_cases hnq : n.factorization q = 0
    · simp [hnq]
    have ha : ¬(q ∈ forbidden B.J B.P ∨ 2 ≤ n.factorization q) := by
      intro hf
      exact hloc (by rw [Harmonic.localWeight,if_neg hnq,if_pos hf])
    exact ⟨by omega,fun hh => False.elim (ha (Or.inl (gap B hq hh)))⟩
  let d : Squarefree.Divisor B.Place := fun j => decide (n.factorization j.val = 1)
  refine ⟨d,Nat.factorization_inj (ix_pos B d).ne' hn.ne' ?_⟩
  ext q
  by_cases hs : q ∈ B.support
  · let j : B.Place := ⟨q,hs⟩
    change (ix B d).factorization j.val = n.factorization j.val
    rw [ix_val]
    have hq : n.factorization j.val ≤ 1 := (hv _ (support_le B hs)).1
    by_cases he : n.factorization j.val = 1
    · simp [d,he]
    · have hz : n.factorization j.val = 0 := by omega
      simp [d,hz]
  have hz : (ix B d).factorization q = 0 := outside (in_support B) _ hs
  rw [hz]
  symm
  by_cases hq : q ∈ places B
  · exact (hv q hq).2 hs
  by_cases hh : Nat.Prime q
  · apply Nat.factorization_eq_zero_of_lt
    by_contra! he
    have hx : (q:ℝ) ≤ B.X := (Nat.cast_le.mpr he).trans hnX
    exact hq (mem_union_left _ (mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hx)),hh⟩))
  exact Nat.factorization_eq_zero_of_non_prime n hh

/-- Convert between the paper's real size cutoff and the natural
floor cutoff without restricting the ambient list to primes ≤ Y. -/
theorem reindex {Y : ℝ} (hy : Y ≤ B.X) :
    Squarefree.H B.p (Squarefree.cut B.p Y) =
      ∑ n ∈ MixedSeries.cut Y, term B n := by
  let S := univ.filter (fun d => Squarefree.index B.p d ≤ Y)
  have hsub : S.image (ix B) ⊆ MixedSeries.cut Y := by
    intro n hn
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hn
    exact MixedSeries.member (ix_pos B d) ((ix_cast B d).trans_le (mem_filter.mp hd).2)
  have hz : ∀ n ∈ MixedSeries.cut Y, n ∉ S.image (ix B) → term B n = 0 := by
    intro n hn hne
    have hn' := (mem_Icc.mp hn).1
    have hy' := (MixedSeries.bounds hn).2
    by_contra ht
    obtain ⟨d,rfl⟩ := preimage B hn' (hy'.trans hy) ht
    rw [ix_cast] at hy'
    exact hne (mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_univ _,hy'⟩,rfl⟩)
  rw [← sum_subset hsub hz,sum_image (g := ix B) (fun _ _ _ _ he => ix_inj B he)]
  unfold Squarefree.H S
  rw [sum_filter]
  exact sum_congr rfl fun d _ => by simp only [term_ix,Squarefree.cut,mul_ite,mul_one,mul_zero]

theorem estimate (hp : ∀ q ∈ B.P, Nat.Prime q) {u M : ℝ}
    (hm : Harmonic.Mertens (p B) u M)
    (hu : (∑ q ∈ forbidden B.J B.P, Real.log (q:ℝ)) ≤ u) :
    PrimeSum.Harmonic B (Harmonic.K M * (Harmonic.ℒ u)^2) ∧
      1/(M * Real.exp 4 * Harmonic.ℒ u) ≤ B.c := by
  have hs := in_places B hp
  have h₂ (i : ↥(places B)) : 2 ≤ p B i := by
    unfold p
    exact_mod_cast (hs _ i.property).two_le
  have hsum := (logs B).trans_le hu
  refine ⟨?_, (Harmonic.c_lower (p B) (bad B) h₂ hm hsum).trans_eq (c_eq B)⟩
  intro Y hy hy'
  rw [reindex B hy',← c_eq B]
  let N := fun z : ↥(places B) → Fin 3 => encode (places B) (fun i => (z i).val)
  have hh (z) : (N z : ℝ) = Harmonic.d (p B) z := by
    unfold N encode Harmonic.d p
    rw [Nat.cast_prod]
    exact prod_congr rfl fun i _ => Nat.cast_pow _ _
  exact Harmonic.valuation_bound (p B) (bad B) h₂ hm hsum hy (val B) N hh
    (fun n hn z => divides hs (fun i => (z i).val) n (mem_Icc.mp hn).1)




/-- Ordinary Mertens product estimate, expressed as a sum of logarithms. -/
def MertensProduct (M : ℝ) : Prop := ∀ x : ℝ, 1 ≤ x →
  (∑ q ∈ primes x, -Real.log (1-1/(q:ℝ))) ≤ Real.log ((1+M)*Harmonic.ℒ x)

def budget (M : ℝ) := 1+M+16*Aggregate.Z

theorem budget_ge {M : ℝ} (hm : PrimeSum.Mertens M) : 1 ≤ budget M := by
  unfold budget
  linarith [hm.1,Aggregate.Z_nonneg]

/-- The sum of the absolutely convergent terms is dominated by the
sum of 16 n^(-3/2) over all positive integers. -/
theorem cost_bound {q : ℕ} (hq : Nat.Prime q) :
    Harmonic.convCost q ≤ 16*Aggregate.decay q := by
  have h₂ : 2 ≤ (q:ℝ) := by exact_mod_cast hq.two_le
  have hp : 0 < (q:ℝ) := by linarith
  have h₁ : 0 < (q:ℝ)-1 := by linarith
  have hs := Real.sqrt_pos_of_pos hp
  have he := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hp.le] at he
  have hl : 2+3*log (q:ℝ) ≤ 8*√(q:ℝ) := by linarith
  unfold Harmonic.convCost Aggregate.decay
  refine le_trans (div_le_div_of_nonneg_right hl (by positivity : 0 ≤ (q:ℝ)*(q-1))) ?_
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [show 8*√(q:ℝ)*((q:ℝ)*√(q:ℝ)) = 8*(q:ℝ)*(√(q:ℝ))^2 by ring,Real.sq_sqrt hp.le]
  nlinarith only [h₂]

theorem sum_cost (hp : ∀ q ∈ B.P, Nat.Prime q) :
    (∑ i, Harmonic.convCost (p B i)) ≤ 16*Aggregate.Z := by
  unfold p
  rw [sum_coe_sort (places B) (fun q : ℕ => Harmonic.convCost q)]
  refine (sum_le_sum (fun i hi => cost_bound (in_places B hp i hi))).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Aggregate.decay_sum _) (by norm_num)

theorem prime_restrict (hp : ∀ q ∈ B.P, Nat.Prime q) (u : ℝ)
    (F : ℝ → ℝ) (hn : ∀ q : ℝ, 2 ≤ q → 0 ≤ F q) :
    (∑ i : ↥(places B), if p B i ≤ u then F (p B i) else 0) ≤
      ∑ q ∈ primes u, F q := by
  unfold p
  rw [sum_coe_sort (places B) (fun q : ℕ => if (q:ℝ) ≤ u then F q else 0), ← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · intro q hq
    obtain ⟨hq,hqu⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hqu)),
      in_places B hp _ hq⟩
  · exact fun i hi _ => hn _ (PrimeSum.prime_bounds hi).1

/-- Restriction to the moving finite list follows from the usual two
Mertens estimates at a real cutoff. No auxiliary Euler bound is needed. -/
theorem mertens_of_standard (hp : ∀ q ∈ B.P, Nat.Prime q) {M u : ℝ}
    (hm : PrimeSum.Mertens M) (hprod : MertensProduct M) (hu : 1 ≤ u) :
    Harmonic.Mertens (p B) u (budget M) := by
  have hm' := hm.1
  have hl := Real.log_nonneg hu
  have hg : 1+M ≤ budget M := by unfold budget; linarith [Aggregate.Z_nonneg]
  have he : 0 < Harmonic.ℒ u := by unfold Harmonic.ℒ; positivity
  refine ⟨hu,budget_ge hm,?_,?_,?_⟩
  · have hnn (q : ℝ) (hq : 2 ≤ q) : 0 ≤ -log (1-1/q) := by
      have hq' : 0 < q := by linarith
      have hx : 1/q ≤ 1 := (div_le_one hq').mpr (by linarith)
      exact neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr hx) (sub_le_self _ (by positivity)))
    exact (prime_restrict B hp u (fun q => -log (1-1/q)) hnn).trans ((hprod u hu).trans
      (Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right hg he.le)))
  · have hnn (q : ℝ) (hq : 2 ≤ q) : 0 ≤ log q / q :=
      div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
    refine (prime_restrict B hp u (fun q => log q/q) hnn).trans ?_
    change PrimeSum.A u ≤ _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hg he.le)
    unfold Harmonic.ℒ
    nlinarith only [(abs_le.mp (hm.2 u hu)).2,mul_nonneg hm' hl]
  · exact (sum_cost B hp).trans (by unfold budget; linarith)




/-- Squarefree product of the test and conductor primes. An empty
forbidden set gives Q = 1. -/
def Q := ∏ q ∈ forbidden B.J B.P, (q:ℝ)

theorem prime_forbidden (hp : ∀ q ∈ B.P, Nat.Prime q)
    {q : ℕ} (hq : q ∈ forbidden B.J B.P) :
    1 ≤ (q:ℝ) := by
  have hh := in_places B hp q (mem_union_right (primes B.X) hq)
  exact_mod_cast hh.one_lt.le

theorem Q_ge (hp : ∀ q ∈ B.P, Nat.Prime q) : 1 ≤ Q B := by
  have he : (1:ℝ) = ∏ _q ∈ forbidden B.J B.P, (1:ℝ) := by simp
  unfold Q
  rw [he]
  exact Finset.prod_le_prod (fun _ _ => zero_le_one) (fun _ hq => prime_forbidden B hp hq)

theorem split_lower (hp : ∀ q ∈ B.P, Nat.Prime q) :
    1 ≤ log (3*Q B) := by
  have hq := Q_ge B hp
  rw [Real.le_log_iff_exp_le (by linarith : 0 < 3*Q B)]
  linarith [Real.exp_one_lt_d9]

theorem split_upper (hp : ∀ q ∈ B.P, Nat.Prime q) :
    (∑ q ∈ forbidden B.J B.P, Real.log (q:ℝ)) ≤ log (3*Q B) := by
  have hq : 0 < Q B := zero_lt_one.trans_le (Q_ge B hp)
  have h : log (Q B) = ∑ q ∈ forbidden B.J B.P, Real.log (q:ℝ) :=
    Real.log_prod _ _ (fun q hq => (zero_lt_one.trans_le (prime_forbidden B hp hq)).ne')
  rw [← h]
  exact Real.log_le_log hq (by linarith)

/-- Equation (10.1) with the actual real cutoff at any 1 ≤ Y ≤ X and
the original logarithmic loss. Both constants are fixed by the two
ordinary Mertens estimates. -/
theorem estimate_exact (hp : ∀ q ∈ B.P, Nat.Prime q) {M : ℝ}
    (hm : PrimeSum.Mertens M) (hprod : MertensProduct M) :
    PrimeSum.Harmonic B (Harmonic.K (budget M)*(1+log (log (3*Q B)))^2) ∧
      1/(budget M*exp 4*(1+log (log (3*Q B)))) ≤ B.c :=
  estimate B hp (mertens_of_standard B hp hm hprod (split_lower B hp)) (split_upper B hp)

end QuadraticTwists.Arithmetic.HarmonicBox
