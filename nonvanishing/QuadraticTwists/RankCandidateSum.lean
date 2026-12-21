import QuadraticTwists.RankInteriorWindow
import QuadraticTwists.CandidateSum

/-! # Grouping the differentiated Fourier sums by candidate triples, §21.1

The regrouping is combinatorial: it uses the kernel only through the
shape of a packet, so the differentiated sums regroup exactly as in §6.
-/
noncomputable section
namespace QuadraticTwists.CandidateSum.Rank
open Real Finset Arithmetic Arithmetic.Sieve Poisson DoublePoisson
open SaddleSum (Triple candidates coefficient mem_candidates coefficient_eq)

def piece (J : Instance) (j l : ℕ) (Q u v : ℕ) (t : Triple) (b : ℤ × ℤ) :=
  transform (t.1*Q) (cut Dyadic.partition (RankKernel.F J j l u v t.1) b) t.2

def integral (J : Instance) (j l : ℕ) (Q u v : ℕ) (ξ : ℝ) (t : Triple) :=
  ∑ b ∈ boxes J Q v ξ t, piece J j l Q u v t b

variable (J : Instance) (j l : ℕ) {D E : Primitive} {Q : ℕ}
  (i : Period Q D) (e : Period Q E) (u v : ℕ) (ξ : ℝ)

theorem row (c : ℕ) (b : ℤ × ℤ) :
    (∑ z ∈ (Frequency.kept J Q v c b).filter (fun z => (c+1,z) ∈ candidates (Q^2*v)),
      DoublePoisson.Rank.packet Dyadic.partition J i e j l u v (c+1) b z) =
    ∑ t ∈ candidates (Q^2*v), if c+1 = t.1 ∧ t.2 ∈ Frequency.kept J Q v c b then
      coefficient i e v t * piece J j l Q u v t b else 0 := by
  rw [← sum_filter]
  refine sum_bij (fun z _ => (c+1,z)) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hk,ht⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨ht,rfl,hk⟩
  · intro z _ w _ he
    exact congrArg Prod.snd he
  · rintro ⟨d,z⟩ ht
    obtain ⟨ht,hc,hz⟩ := mem_filter.mp ht
    change c+1 = d at hc
    subst d
    exact ⟨z,mem_filter.mpr ⟨hz,ht⟩,rfl⟩
  · intro z hz
    have hp := (mem_candidates.mp (mem_filter.mp hz).2).2.1
    have hn : z ≠ 0 := by intro h; simp [h] at hp
    rw [DoublePoisson.Rank.packet,if_neg hn,coefficient_eq]
    rfl

theorem column (t : Triple) (ht : t ∈ candidates (Q^2*v)) :
    (∑ c ∈ Window.moduli (K J) Q v ξ, ∑ b ∈ Window.boxes J Q v ξ c,
      if c+1 = t.1 ∧ t.2 ∈ Frequency.kept J Q v c b then
        coefficient i e v t * piece J j l Q u v t b else 0) =
    coefficient i e v t * integral J j l Q u v ξ t := by
  have hp := (mem_candidates.mp ht).1
  rw [integral, boxes, Finset.mul_sum, sum_filter]
  by_cases hj : t.1-1 ∈ Window.moduli (K J) Q v ξ
  · rw [sum_eq_single_of_mem (t.1-1) hj]
    · simp only [Nat.sub_add_cancel hp, hj, true_and]
    intro c _ hne
    have he : c+1 ≠ t.1 := by omega
    simp [he]
  simp only [hj,false_and,if_false,sum_const_zero]
  refine sum_eq_zero fun c hc => ?_
  have he : c+1 ≠ t.1 := by
    intro he
    exact hj ((by omega : t.1-1 = c).symm ▸ hc)
  simp [he]

/-- **The stationary part of the differentiated window, regrouped.** -/
theorem regroup :
    Frequency.Rank.interior J j l i e u v ξ =
      SaddleSum.sum i e v (candidates (Q^2*v)) (integral J j l Q u v ξ) := by
  unfold Frequency.Rank.interior SaddleSum.sum
  simp_rw [row J j l i e u v]
  simp_rw [sum_comm (t := candidates (Q^2*v))]
  exact sum_congr rfl (column J j l i e u v ξ)

end QuadraticTwists.CandidateSum.Rank
