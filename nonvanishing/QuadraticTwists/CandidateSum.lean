import QuadraticTwists.Interior

/-! # Grouping the retained Fourier sums by candidate triples
The modulus in a triple is c, while the truncation uses j = c-1.
The retained set of scales depends on the triple. -/
noncomputable section
namespace QuadraticTwists.CandidateSum
open Real Finset Arithmetic Arithmetic.Sieve Poisson DoublePoisson
open SaddleSum (Triple candidates coefficient mem_candidates)

def boxes (J : Instance) (Q v : ℕ) (ξ : ℝ) (t : Triple) :=
  (Window.boxes J Q v ξ (t.1-1)).filter fun b =>
    t.1-1 ∈ Window.moduli (K J) Q v ξ ∧ t.2 ∈ Frequency.kept J Q v (t.1-1) b

def piece (J L : Instance) (Q u v : ℕ) (t : Triple) (b : ℤ × ℤ) :=
  transform (t.1*Q) (cut Dyadic.partition (Kernel.F J L u v t.1) b) t.2

def integral (J L : Instance) (Q u v : ℕ) (ξ : ℝ) (t : Triple) :=
  ∑ b ∈ boxes J Q v ξ t, piece J L Q u v t b

def bound := Frequency.boxConstant^2

theorem bound_pos : 0 < bound := pow_pos Frequency.constant_pos 2

theorem count (J : Instance) (Q v : ℕ) (ξ : ℝ) (t : Triple) :
    ((boxes J Q v ξ t).card:ℝ) ≤ bound * (1+log (K J))^2 := by
  have hk := (weight_gt J).le
  have hl := log_nonneg (show 1 ≤ 1+Window.κ^2 by nlinarith)
  have h₂ := log_pos (show (1:ℝ) < 2 by norm_num)
  have h := log_nonneg hk
  have hw : Window.width (K J) ≤ ((log (1+Window.κ^2)+3)/log 2)*(1+log (K J)) := by
    rw [Window.width, div_mul_eq_mul_div, div_le_div_iff_of_pos_right h₂]
    nlinarith [mul_nonneg hl h]
  unfold boxes bound
  rw [← mul_pow]
  refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
  refine (Window.count_boxes J Q v ξ (t.1-1)).trans ?_
  apply pow_le_pow_left₀ (by linarith [Window.width_pos hk])
  unfold Frequency.boxConstant
  linarith

end QuadraticTwists.CandidateSum

namespace QuadraticTwists.CandidateSum
open Real Finset Arithmetic Arithmetic.Sieve Poisson DoublePoisson
open SaddleSum (Triple candidates coefficient mem_candidates coefficient_eq)

variable (J L : Instance) {D E : Primitive} {Q : ℕ} (i : Period Q D) (e : Period Q E)
  (u v : ℕ) (ξ : ℝ)

theorem row (j : ℕ) (b : ℤ × ℤ) :
    (∑ z ∈ (Frequency.kept J Q v j b).filter (fun z => (j+1,z) ∈ candidates (Q^2*v)),
      packet Dyadic.partition J L i e u v (j+1) b z) =
    ∑ t ∈ candidates (Q^2*v), if j+1 = t.1 ∧ t.2 ∈ Frequency.kept J Q v j b then
      coefficient i e v t * piece J L Q u v t b else 0 := by
  rw [← sum_filter]
  refine sum_bij (fun z _ => (j+1,z)) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hk,ht⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨ht,rfl,hk⟩
  · intro z _ w _ he
    exact congrArg Prod.snd he
  · rintro ⟨c,z⟩ ht
    obtain ⟨ht,hc,hz⟩ := mem_filter.mp ht
    change j+1 = c at hc
    subst c
    exact ⟨z,mem_filter.mpr ⟨hz,ht⟩,rfl⟩
  · intro z hz
    have hp := (mem_candidates.mp (mem_filter.mp hz).2).2.1
    have hn : z ≠ 0 := by intro h; simp [h] at hp
    rw [packet,if_neg hn,coefficient_eq]
    rfl

theorem column (t : Triple) (ht : t ∈ candidates (Q^2*v)) :
    (∑ j ∈ Window.moduli (K J) Q v ξ, ∑ b ∈ Window.boxes J Q v ξ j,
      if j+1 = t.1 ∧ t.2 ∈ Frequency.kept J Q v j b then
        coefficient i e v t * piece J L Q u v t b else 0) =
    coefficient i e v t * integral J L Q u v ξ t := by
  have hp := (mem_candidates.mp ht).1
  rw [integral, boxes, Finset.mul_sum, sum_filter]
  by_cases hj : t.1-1 ∈ Window.moduli (K J) Q v ξ
  · rw [sum_eq_single_of_mem (t.1-1) hj]
    · simp only [Nat.sub_add_cancel hp, hj, true_and]
    intro j _ hne
    have he : j+1 ≠ t.1 := by omega
    simp [he]
  simp only [hj,false_and,if_false,sum_const_zero]
  refine sum_eq_zero fun j hj' => ?_
  have he : j+1 ≠ t.1 := by
    intro he
    exact hj ((by omega : t.1-1 = j).symm ▸ hj')
  simp [he]

theorem regroup :
    Frequency.interior J L i e u v ξ =
      SaddleSum.sum i e v (candidates (Q^2*v)) (integral J L Q u v ξ) := by
  unfold Frequency.interior SaddleSum.sum
  simp_rw [row J L i e u v]
  simp_rw [sum_comm (t := candidates (Q^2*v))]
  exact sum_congr rfl (column J L i e u v ξ)

end QuadraticTwists.CandidateSum
