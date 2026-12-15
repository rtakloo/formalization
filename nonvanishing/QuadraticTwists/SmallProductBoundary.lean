import QuadraticTwists.SmallProductTensor
import QuadraticTwists.CrossUniform

/-! # Theorem 20.3. Boundary energy on arbitrary subsets of primes

Removing coordinates decreases both the total mass and the mass in a
fixed interval of indices. A coordinate mask imposes ramification on
one side of a bilinear form independently of the other side. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve.SmallProduct
open Finset Real Squarefree MixedSeries
open scoped Classical

def pr (S : Finset ℕ) (j : ↥S) : ℝ := j.val

def prefixMass (S : Finset ℕ) (X : ℝ) := Squarefree.H (pr S) (Squarefree.cut (pr S) X)

def layer (S : Finset ℕ) (X Z : ℝ) := prefixMass S X - prefixMass S Z

def mask (L : Finset ℕ) (p : ℕ) (b : Bool) : ℝ := if b = true ∧ p ∉ L then 0 else 1

def restricted (L S : Finset ℕ) (X : ℝ) (m : Divisor ↥S) :=
  (∏ i : ↥S, mask L i.val (m i)) * Squarefree.cut (pr S) X m

variable {S : Finset ℕ} {X Z : ℝ}

theorem mass_pos (hp : ∀ p ∈ S, Nat.Prime p) (m : Divisor ↥S) :
    0 ≤ Squarefree.weight (pr S) m := by
  refine prod_nonneg fun i _ => ?_
  have h : 1 < pr S i := by unfold pr; exact_mod_cast (hp _ i.property).one_lt
  unfold mass
  split
  · exact one_div_nonneg.mpr (by linarith)
  norm_num

theorem layer_eq (S : Finset ℕ) (X Z : ℝ) :
    layer S X Z = ∑ m : Divisor ↥S, Squarefree.weight (pr S) m *
      (Squarefree.cut (pr S) X m - Squarefree.cut (pr S) Z m) := by
  simp [layer,prefixMass,Squarefree.H,mul_sub,sum_sub_distrib]

theorem cut_mono (h : Z ≤ X) (m : Divisor ↥S) :
    Squarefree.cut (pr S) Z m ≤ Squarefree.cut (pr S) X m := by
  unfold Squarefree.cut
  split <;> split <;> norm_num; linarith

theorem layer_nonneg (hp : ∀ p ∈ S, Nat.Prime p) (h : Z ≤ X) : 0 ≤ layer S X Z := by
  rw [layer_eq]
  exact sum_nonneg fun m _ => mul_nonneg (mass_pos hp m) (sub_nonneg.mpr (cut_mono h m))

theorem layer_insert {p : ℕ} (ho : p ∉ S) (hp : ∀ q ∈ insert p S, Nat.Prime q)
    (h : Z ≤ X) : layer S X Z ≤ layer (insert p S) X Z := by
  rw [layer_eq,layer_eq,split_sum ho,Fintype.sum_bool]
  refine le_add_of_nonneg_of_le (sum_nonneg fun m _ => mul_nonneg (mass_pos hp _)
    (sub_nonneg.mpr (cut_mono h _))) ?_
  apply le_of_eq
  refine sum_congr rfl fun m _ => ?_
  simp only [Squarefree.weight,Squarefree.cut,index,pr,split_prod ho,split_here,split_old,
    Bool.false_eq_true,if_false,one_mul,mass]

theorem layer_mono {U : Finset ℕ} (hu : U ⊆ S) (hp : ∀ p ∈ S, Nat.Prime p)
    (h : Z ≤ X) : layer U X Z ≤ layer S X Z := by
  have hs : ∀ T : Finset ℕ, (∀ p ∈ T ∪ U, Nat.Prime p) → layer U X Z ≤ layer (T ∪ U) X Z := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T _ ih =>
      rw [insert_union]
      intro hh
      by_cases hmem : p ∈ T ∪ U
      · rw [insert_eq_of_mem hmem] at hh ⊢
        exact ih hh
      exact (ih fun _ h' => hh _ (mem_insert_of_mem h')).trans (layer_insert hmem hh h)
  simpa only [union_eq_left.mpr hu] using hs S (by rwa [union_eq_left.mpr hu])

theorem prefix_mono {U : Finset ℕ} (hu : U ⊆ S) (hp : ∀ p ∈ S, Nat.Prime p)
    (h : 0 ≤ X) : prefixMass U X ≤ prefixMass S X := by
  have h0 (T : Finset ℕ) (ht : T ⊆ S) : prefixMass T 0 = 0 := by
    unfold prefixMass Squarefree.H
    refine sum_eq_zero fun m _ => ?_
    have hv := zero_lt_one.trans_le (vol_ge_one (S:=T) (fun p h => hp _ (ht h)) m)
    change 0 < index (pr T) m at hv
    rw [Squarefree.cut,if_neg (not_le.mpr hv),mul_zero]
  simpa only [layer,h0 U hu,h0 S (Subset.refl _),sub_zero] using layer_mono hu hp h

theorem mask_values (L : Finset ℕ) (m : Divisor ↥S) :
    (∏ i : ↥S, mask L i.val (m i)) = 0 ∨ (∏ i : ↥S, mask L i.val (m i)) = 1 := by
  by_cases h : ∃ i : ↥S, m i = true ∧ i.val ∉ L
  · obtain ⟨i,hi⟩ := h
    exact Or.inl (prod_eq_zero (mem_univ i) (if_pos hi))
  exact Or.inr (prod_eq_one fun i _ => if_neg (fun hi => h ⟨i,hi⟩))

theorem energy_le (L : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p) (h : Z ≤ X) :
    energy (pr S) (restricted L S Z) ≤ prefixMass S X := by
  refine sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (mass_pos hp m)
  refine le_trans ?_ (cut_mono h m)
  unfold restricted
  rcases mask_values L m with hm|hm <;> rw [hm,Squarefree.cut] <;> split <;> norm_num

theorem energy_diff (L : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p) {x : ℝ}
    (hl : Z ≤ x) (hu : x ≤ X) :
    energy (pr S) (restricted L S X - restricted L S x) ≤ layer S X Z := by
  rw [layer_eq]
  refine sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (mass_pos hp m)
  rw [Pi.sub_apply,restricted,restricted]
  rcases mask_values L m with hm|hm
  · rw [hm,zero_mul,zero_mul,sub_zero,zero_pow (by decide)]
    exact sub_nonneg.mpr (cut_mono (hl.trans hu) m)
  rw [hm,one_mul,one_mul]
  have h₁ := cut_mono hl m
  have h₂ := cut_mono hu m
  unfold Squarefree.cut at *
  split_ifs at * <;> norm_num at *

end QuadraticTwists.Arithmetic.Sieve.SmallProduct
