import QuadraticTwists.TestedLinear
import QuadraticTwists.Transfer

/-! # Finite local support and uniform bounds for the square-index test -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Transfer
open Finset Sieve

/-- Deligne's prime bound for the normalized eigenvalues. -/
def Ramanujan : Prop :=
  ∀ F : Population, ∀ i, ∀ p : ℕ, Nat.Prime p → |Sieve.eigen F i p| ≤ 2

def places (N : ℕ) := (Finset.range (N+1)).filter Nat.Prime

theorem places_prime (N : ℕ) : ∀ p ∈ places N, Nat.Prime p :=
  fun _ h => (mem_filter.mp h).2

theorem local_square (N : ℕ) {m : ℕ} (hm : m ∈ Finset.range N) :
    Sieve.LocalIndex (places N) ((m+1)^2) := by
  refine ⟨by positivity,?_⟩
  intro p hp hd
  have h := Nat.le_of_dvd (Nat.succ_pos m) (hp.dvd_of_dvd_pow hd)
  exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hm; omega),hp⟩

/-- A coarse bound suffices because the square-index length is fixed.
The induction retains the second Hecke branch at p dividing r. -/
theorem eigen_bound (H : SecondStart.Hecke) (D : Ramanujan)
    (F : Population) (i : Fin F.d) (n : ℕ) (hn : 0 < n) :
    |eigen F i n| ≤ (n:ℝ)^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases ho : n = 1
    · simp [ho,eigen_one]
    obtain ⟨p,hp,r,rfl⟩ := Nat.exists_prime_and_dvd ho
    have hr := Nat.pos_of_mul_pos_left hn
    have hlt : r < p*r := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hr
    have hd : (if p ∣ r then |eigen F i (r/p)| else 0) ≤ (r:ℝ)^2 := by
      split
      · rename_i hd
        have hh := Nat.div_le_self r p
        exact (ih (r/p) (hh.trans_lt hlt)
          (Nat.div_pos (Nat.le_of_dvd hr hd) hp.pos)).trans (by gcongr)
      · positivity
    have he : eigen F i (p*r) =
        eigen F i p * eigen F i r - (if p ∣ r then eigen F i (r/p) else 0) := by
      rw [eq_sub_iff_add_eq,H _ _ _ _ hp.pos hr,hp.divisors,
        sum_insert (by simp [hp.ne_one.symm])]
      simp [Nat.div_self hp.pos]
    rw [he,Nat.cast_mul,mul_pow]
    apply (abs_sub _ _).trans
    rw [abs_mul,apply_ite abs,abs_zero]
    apply (add_le_add (mul_le_mul (D F i p hp) (ih r hlt hr) (abs_nonneg _) (by norm_num)) hd).trans
    have h₂ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    calc
      _ = 3 * (r:ℝ)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

theorem observable_bound (H : SecondStart.Hecke) (D : Ramanujan) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Population) (i : Fin F.d), |observable F N i| ≤ C := by
  refine ⟨1 + ∑ m ∈ range N, |u m| * (((m+1)^2:ℕ):ℝ)^2, by positivity,?_⟩
  intro F i
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  apply sum_le_sum
  intro m _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (eigen_bound H D F i ((m+1)^2) (by positivity)) (abs_nonneg _)

theorem test_bound (D : Ramanujan) (J : Instance) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (i : Fin J.F.d) :
    |Sieve.test J P i| ≤ (4:ℝ)^P.card := by
  rw [Sieve.test,Finset.abs_prod,← prod_const]
  apply prod_le_prod (fun _ _ => abs_nonneg _)
  intro p h
  have ha := FirstMoment.character J.D p
  have ha₂ := pow_le_pow_left₀ (abs_nonneg _) ha 2
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_sub _ _) le_rfl).trans
  rw [abs_one,abs_mul,abs_pow]
  have hm := mul_le_mul ha (D _ i p (hp p h)) (abs_nonneg _) zero_le_one
  linarith only [hm,ha₂]

end QuadraticTwists.Arithmetic.Transfer
