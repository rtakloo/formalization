import QuadraticTwists.ModelBase
import QuadraticTwists.HarmonicBox

/-! # From the local Chebyshev recursion to the full Hecke relation

The same finite support contains all prime divisors of the two input
indices and the indices in their Hecke product. On that support the
choice of local contraction orders is equivalent to a common divisor.
-/
noncomputable section
namespace QuadraticTwists.Typical
open Finset Arithmetic.HarmonicBox

theorem coefficient_prime (x : ℕ → ℝ) {p : ℕ} (hp : Nat.Prime p) :
    coefficient x p = x p := by
  simp [coefficient,hp.primeFactors,hp.factorization,U]

/-- Moving one Chebyshev index from right to left telescopes the
difference until the second factor has index one. -/
theorem U_step (a b : ℕ) (z : ℝ) :
    U (a+1) z * U (b+1) z - U a z * U b z = U (a+b+2) z := by
  have step (n : ℕ) : U (n+2) z = z * U (n+1) z - U n z := by rw [U]
  induction b generalizing a with
  | zero =>
    change U (a+1) z * z - U a z * 1 = U (a+2) z
    rw [step]; ring
  | succ b ih =>
    rw [show a + (b+1) + 2 = a+1+b+2 by omega,← ih (a+1),step a,step b]
    ring

theorem U_product_range (a b : ℕ) (z : ℝ) :
    U a z * U b z = ∑ k ∈ range (min a b + 1), U ((a-k)+(b-k)) z := by
  induction a generalizing b with
  | zero => simp [U]
  | succ a ih =>
    cases b with
    | zero => simp [U]
    | succ b =>
      rw [show min (a+1) (b+1) = min a b + 1 by omega,Finset.sum_range_succ']
      simp only [tsub_zero,Nat.succ_sub_succ_eq_sub,
        show a+1+(b+1) = a+b+2 by omega]
      rw [← ih b]
      linarith only [U_step a b z]

theorem U_product (a b : ℕ) (z : ℝ) :
    U a z * U b z = ∑ k : Fin (min a b + 1), U ((a-k.val)+(b-k.val)) z := by
  rw [U_product_range,← Fin.sum_univ_eq_sum_range]

variable {S : Finset ℕ} {r t : ℕ}

theorem coefficient_on (x : ℕ → ℝ) (hr : r.primeFactors ⊆ S) :
    coefficient x r = ∏ p : ↥S, U (r.factorization p.val) (x p.val) := by
  rw [coefficient,prod_coe_sort S (fun p => U (r.factorization p) (x p))]
  refine Finset.prod_subset hr fun p _ h => ?_
  have hz : r.factorization p = 0 := by
    by_contra hx
    exact h (by rw [← Nat.support_factorization,Finsupp.mem_support_iff]; exact hx)
  rw [hz,U]


abbrev Orders (S : Finset ℕ) (r t : ℕ) :=
  (p : ↥S) → Fin (min (r.factorization p.val) (t.factorization p.val) + 1)

def commonDivisor (k : Orders S r t) :=
  encode S (fun p => (k p).val)

theorem common_dvd (hs : ∀ p ∈ S, Nat.Prime p) (hr : 0 < r) (ht : 0 < t)
    (k : Orders S r t) : commonDivisor k ∣ r ∧ commonDivisor k ∣ t := by
  rw [commonDivisor,divides hs _ _ hr,divides hs _ _ ht]
  exact ⟨fun p => (le_min_iff.mp (Nat.le_of_lt_succ (k p).isLt)).1,
    fun p => (le_min_iff.mp (Nat.le_of_lt_succ (k p).isLt)).2⟩


theorem common_val (hs : ∀ p ∈ S, Nat.Prime p) (k : Orders S r t) (p : ↥S) :
    (commonDivisor k).factorization p.val = (k p).val :=
  inside hs _ _

theorem common_injective (hs : ∀ p ∈ S, Nat.Prime p) :
    Function.Injective (commonDivisor (S := S) (r := r) (t := t)) := by
  intro k l h
  funext p
  exact Fin.ext (by rw [← common_val hs k p,← common_val hs l p,h])

theorem common_surjective (hs : ∀ p ∈ S, Nat.Prime p) (hr : 0 < r) (ht : 0 < t)
    (hS : r.primeFactors ⊆ S) {b : ℕ} (hb : b ∣ r) (hb' : b ∣ t) :
    ∃ k : Orders S r t, commonDivisor k = b := by
  have hb₀ := Nat.pos_of_dvd_of_pos hb hr
  have h₁ := (Nat.factorization_le_iff_dvd hb₀.ne' hr.ne').mpr hb
  have h₂ := (Nat.factorization_le_iff_dvd hb₀.ne' ht.ne').mpr hb'
  let k : Orders S r t := fun p => ⟨b.factorization p.val,
    Nat.lt_succ_of_le (le_min (h₁ p.val) (h₂ p.val))⟩
  have hk : 0 < commonDivisor k := positive hs _
  refine ⟨k,Nat.factorization_inj hk.ne' hb₀.ne' ?_⟩
  ext p
  by_cases h : p ∈ S
  · exact common_val hs k ⟨p,h⟩
  have hp : b.factorization p = 0 := by
    by_contra hne
    apply h
    apply hS
    apply Nat.primeFactors_mono hb hr.ne'
    rwa [← Nat.support_factorization,Finsupp.mem_support_iff]
  rw [commonDivisor,outside hs _ h,hp]

theorem contraction (x : ℕ → ℝ) (hs : ∀ p ∈ S, Nat.Prime p) (hr : 0 < r) (ht : 0 < t)
    (h₁ : r.primeFactors ⊆ S) (h₂ : t.primeFactors ⊆ S) (k : Orders S r t) :
    (∏ p : ↥S, U (r.factorization p.val - (k p).val +
      (t.factorization p.val - (k p).val)) (x p.val)) =
    coefficient x (r/commonDivisor k * (t/commonDivisor k)) := by
  obtain ⟨hd,hd'⟩ := common_dvd hs hr ht k
  have hp : 0 < commonDivisor k := positive hs _
  have h₃ := Nat.div_pos (Nat.le_of_dvd hr hd) hp
  have h₄ := Nat.div_pos (Nat.le_of_dvd ht hd') hp
  have h₅ : (r/commonDivisor k * (t/commonDivisor k)).primeFactors ⊆ S := by
    rw [Nat.primeFactors_mul h₃.ne' h₄.ne']
    exact union_subset ((Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) hr.ne').trans h₁)
      ((Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd') ht.ne').trans h₂)
  rw [coefficient_on x h₅]
  refine prod_congr rfl fun p _ => ?_
  rw [Nat.factorization_mul h₃.ne' h₄.ne',Nat.factorization_div hd,Nat.factorization_div hd',
    Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.tsub_apply,common_val hs]


/-- No support cutoff is imposed on the input indices. The common-divisor
sum includes every contraction, even when both inputs share prime powers. -/
theorem coefficient_hecke (x : ℕ → ℝ) : Hecke (coefficient x) := by
  intro r t hr ht
  let S := r.primeFactors ∪ t.primeFactors
  have h₁ : r.primeFactors ⊆ S := subset_union_left
  have h₂ : t.primeFactors ⊆ S := subset_union_right
  have hs : ∀ p ∈ S, Nat.Prime p := by
    intro p h
    exact (mem_union.mp h).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
  rw [coefficient_on x h₁,coefficient_on x h₂,← prod_mul_distrib,← sum_filter]
  simp_rw [U_product]
  rw [Fintype.prod_sum]
  refine sum_bij (fun k _ => commonDivisor k) ?_ ?_ ?_ ?_
  · intro k _
    obtain ⟨hd,hd'⟩ := common_dvd hs hr ht k
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hr.ne'⟩,hd'⟩
  · exact fun _ _ _ _ he => common_injective hs he
  · intro b hb
    obtain ⟨hd,hd'⟩ := mem_filter.mp hb
    obtain ⟨k,hk⟩ := common_surjective hs hr ht h₁ (Nat.mem_divisors.mp hd).1 hd'
    exact ⟨k,mem_univ _,hk⟩
  · exact fun k _ => contraction x hs hr ht h₁ h₂ k

end QuadraticTwists.Typical
