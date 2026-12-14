import QuadraticTwists.LocalGeometric

/-! # Uniform convergence of the local expansion for Lemma 11.1

The summable majorant (2j+1)/2ʲ works at every prime and for every
form. Multiply one prime at a time, keeping both a uniform bound
and an error sequence independent of the weight and form.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Transfer
open Filter Topology Finset Real

theorem local_geometric (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    Tendsto (fun j => ∏ p ∈ P, ∑ m ∈ range j, 1/((p:ℝ)^m)^2)
      atTop (𝓝 (localZ P)) := by
  unfold localZ
  refine tendsto_finset_prod P fun p h => ?_
  have h₁ : 1 < (p:ℝ) := by exact_mod_cast (hp p h).one_lt
  have h₂ : 1 < (p:ℝ)^2 := by nlinarith
  have hq : 1/(p:ℝ)^2 < 1 := (div_lt_one (by linarith : 0 < (p:ℝ)^2)).mpr h₂
  have ht := (hasSum_geometric_of_lt_one (by positivity) hq).tendsto_sum_nat
  exact ht.congr fun j => sum_congr rfl fun m _ => by rw [div_pow,one_pow,pow_right_comm]

namespace Majorant

def term (j : ℕ) := (2*(j:ℝ)+1)/(2:ℝ)^j
def bound := ∑' m, term m
def tail (j : ℕ) := bound - ∑ m ∈ range j, term m

theorem nonneg (j : ℕ) : 0 ≤ term j := by unfold term; positivity

theorem summable : Summable term := by
  simpa only [term,Nat.cast_ofNat] using local_majorant Nat.prime_two

theorem bound_nonneg : 0 ≤ bound := tsum_nonneg nonneg

theorem partial_bound (j : ℕ) : ∑ m ∈ range j, term m ≤ bound :=
  summable.sum_le_tsum _ fun m _ => nonneg m

theorem tail_nonneg (j : ℕ) : 0 ≤ tail j := sub_nonneg.mpr (partial_bound j)

theorem tail_zero : Tendsto tail atTop (𝓝 0) := by
  simpa only [tail,bound,sub_self] using summable.hasSum.tendsto_sum_nat.const_sub bound

variable {f : ℕ → ℝ} {v : ℝ}

theorem bounded (hf : ∀ j, |f j| ≤ term j) (j : ℕ) :
    |∑ m ∈ range j, f m| ≤ bound :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun m _ => hf m).trans (partial_bound j))

theorem full (hv : HasSum f v) (hf : ∀ j, |f j| ≤ term j) : |v| ≤ bound :=
  le_of_tendsto hv.tendsto_sum_nat.abs (Eventually.of_forall (bounded hf))

theorem estimate (hv : HasSum f v) (hf : ∀ j, |f j| ≤ term j) (j : ℕ) :
    |v - ∑ m ∈ range j, f m| ≤ tail j := by
  apply le_of_tendsto_of_tendsto
    (hv.tendsto_sum_nat.sub_const (∑ m ∈ range j, f m)).abs
    (summable.hasSum.tendsto_sum_nat.sub_const (∑ m ∈ range j, term m))
  filter_upwards [eventually_ge_atTop j] with k hk
  have h := range_mono hk
  rw [← sum_sdiff_eq_sub h,← sum_sdiff_eq_sub h]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => hf m)

/-- The accumulated error in multiplying a fixed finite set of
uniformly convergent series. -/
theorem products {I : Type*} (P : Finset ℕ) (w : I → ℕ → ℝ) (a : I → ℕ → ℕ → ℝ)
    (h : ∀ p ∈ P, ∀ i, HasSum (a i p) (w i p)) (ha : ∀ p ∈ P, ∀ i j, |a i p j| ≤ term j) :
    ∃ (C : ℝ) (e : ℕ → ℝ), 0 ≤ C ∧ (∀ j, 0 ≤ e j) ∧ Tendsto e atTop (𝓝 0) ∧
      (∀ i, |∏ p ∈ P, w i p| ≤ C) ∧
      (∀ j i, |∏ p ∈ P, ∑ m ∈ range j, a i p m| ≤ C) ∧
      (∀ j i, |(∏ p ∈ P, w i p) - ∏ p ∈ P, ∑ m ∈ range j, a i p m| ≤ e j) := by
  induction P using Finset.induction_on with
  | empty => exact ⟨1,fun _ => 0,zero_le_one,fun _ => le_rfl,tendsto_const_nhds,
      by simp,by simp,by simp⟩
  | @insert p P hn ih =>
    have hp := h p (mem_insert_self _ _)
    have h₁ := ha p (mem_insert_self _ _)
    obtain ⟨C,e,hC,he,hl,hb,ht,hd⟩ := ih (fun q hq => h q (mem_insert_of_mem hq))
      (fun q hq => ha q (mem_insert_of_mem hq))
    refine ⟨bound*C,fun j => tail j*C + bound*e j,mul_nonneg bound_nonneg hC,?_,?_,?_,?_,?_⟩
    · intro j
      exact add_nonneg (mul_nonneg (tail_nonneg j) hC) (mul_nonneg bound_nonneg (he j))
    · simpa using (tail_zero.mul_const C).add (hl.const_mul bound)
    · intro i
      rw [prod_insert hn,abs_mul]
      exact mul_le_mul (full (hp i) (h₁ i)) (hb i) (abs_nonneg _) bound_nonneg
    · intro j i
      rw [prod_insert hn,abs_mul]
      exact mul_le_mul (bounded (h₁ i) j) (ht j i) (abs_nonneg _) bound_nonneg
    intro j i
    rw [prod_insert hn,prod_insert hn,
      show ∀ x y s t : ℝ, x*y-s*t = (x-s)*y + s*(y-t) from fun _ _ _ _ => by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul (estimate (hp i) (h₁ i) j) (hb i) (abs_nonneg _)
      (tail_nonneg j)) (mul_le_mul (bounded (h₁ i) j) (hd j i) (abs_nonneg _) bound_nonneg)

end Majorant

/-- A common error sequence for all weights and all eigenforms, with
the same bound on the limiting product and every truncation. -/
theorem local_product (H : SecondStart.Hecke) (D : Ramanujan) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p)
    (hs : ∀ p ∈ P, ∀ (F : Population) i, HasSum (localTerm F i p) (primeW F i p)) :
    ∃ (C : ℝ) (e : ℕ → ℝ), 0 ≤ C ∧ (∀ j, 0 ≤ e j) ∧ Tendsto e atTop (𝓝 0) ∧
      (∀ (F : Population) i, |localW F P i| ≤ C) ∧
      (∀ j (F : Population) i, |∏ p ∈ P, ∑ m ∈ range j, localTerm F i p m| ≤ C) ∧
      (∀ j (F : Population) i,
        |localW F P i - ∏ p ∈ P, ∑ m ∈ range j, localTerm F i p m| ≤ e j) := by
  let I := Σ F : Population, Fin F.d
  let w (z : I) := primeW z.1 z.2
  let a (z : I) := localTerm z.1 z.2
  have h (p : ℕ) (hP : p ∈ P) (z : I) (j : ℕ) : |a z p j| ≤ Majorant.term j := by
    apply (local_term_bound H D (hp p hP) _ _ j).trans
    unfold Majorant.term
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (hp p hP).two_le) _
  obtain ⟨C,e,hC,he,hl,hb,ht,hd⟩ := Majorant.products P w a
    (fun p hP z => hs p hP z.1 z.2) h
  exact ⟨C,e,hC,he,hl,fun F i => hb ⟨F,i⟩,fun j F i => ht j ⟨F,i⟩,
    fun j F i => hd j ⟨F,i⟩⟩

end QuadraticTwists.Arithmetic.Transfer
