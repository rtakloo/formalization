import QuadraticTwists.ProductInterior

/-! # Regrouping over the signed frequency pairs and the modulus in §20.1 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.ProductTail
open Real Finset DoublePoisson Poisson ProductPeriod TraceError SaddleSum Sieve
open scoped Classical

variable (P : Pair) (u v : ℕ) (ξ : ℝ)

def boxes (t : Triple) :=
  (grid (left P) (Joint.second P) v ξ (t.1-1)).filter fun b =>
    t.1-1 ∈ levels (left P) (Joint.second P) v ξ ∧ t.2 ∈ activeModes P v (t.1-1) b

def piece (t : Triple) (b : ℤ × ℤ) :=
  ProductPeriod.fourier (t.1*P.D₁.q) (t.1*P.D₂.q)
    (cut Dyadic.partition (Kernel.F (left P) (Joint.second P) u v t.1) b) t.2

def totalIntegral (t : Triple) := ∑ b ∈ boxes P v ξ t, piece P u v t b

theorem row (j : ℕ) (b : ℤ × ℤ) :
    (∑ z ∈ (activeModes P v j b).filter (fun z => (j+1,z) ∈ candidates (P.D₁.q*P.D₂.q*v)),
      modes P u v j b z) =
    ∑ t ∈ candidates (P.D₁.q*P.D₂.q*v), if j+1 = t.1 ∧ t.2 ∈ activeModes P v j b then
      ProductPeriod.entry (Gauss.data P.D₁) (Gauss.data P.D₂) v t * piece P u v t b else 0 := by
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
    rw [modes,ProductPeriod.wave,if_neg hn,ProductPeriod.entry,dif_pos (Nat.succ_pos j)]
    rfl

theorem column (t : Triple) (ht : t ∈ candidates (P.D₁.q*P.D₂.q*v)) :
    (∑ j ∈ levels (left P) (Joint.second P) v ξ, ∑ b ∈ grid (left P) (Joint.second P) v ξ j,
      if j+1 = t.1 ∧ t.2 ∈ activeModes P v j b then
        ProductPeriod.entry (Gauss.data P.D₁) (Gauss.data P.D₂) v t * piece P u v t b else 0) =
    ProductPeriod.entry (Gauss.data P.D₁) (Gauss.data P.D₂) v t * totalIntegral P u v ξ t := by
  have hp := (mem_candidates.mp ht).1
  rw [totalIntegral, boxes, Finset.mul_sum, sum_filter]
  by_cases hj : t.1-1 ∈ levels (left P) (Joint.second P) v ξ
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
    inside P u v ξ =
      ∑ t ∈ candidates (P.D₁.q*P.D₂.q*v),
        ProductPeriod.entry (Gauss.data P.D₁) (Gauss.data P.D₂) v t * totalIntegral P u v ξ t := by
  unfold inside
  simp_rw [row P u v]
  simp_rw [sum_comm (t := candidates (P.D₁.q*P.D₂.q*v))]
  exact sum_congr rfl (column P u v ξ)

theorem approximate (A : Formula) (H : MellinBounds.Inputs) {η ξ R : ℝ}
    (ha : 0 < R) (hξ : 0 < ξ) (hs : ξ ≤ 1/20) (hg : 2*ξ < η) :
    ∃ C k₀ : ℝ, 0 < C ∧ ∀ P : Pair, k₀ ≤ K (left P) → P.D₂.q < P.D₁.q →
      ∀ u v : ℕ, 0 < u → 0 < v → (P.D₁.q:ℝ)*P.D₂.q*v ≤ K (left P)^(1-η) →
      ‖MixedTrace.separate P Dyadic.partition u v -
        ∑ t ∈ candidates (P.D₁.q*P.D₂.q*v),
          ProductPeriod.entry (Gauss.data P.D₁) (Gauss.data P.D₂) v t *
            totalIntegral P u v ξ t‖ ≤ C*K (left P)^(-R) := by
  obtain ⟨B,k₁,hB,h₁⟩ := truncate A H hξ hs ha
  obtain ⟨C,k₂,hC,h₂⟩ := eliminate_modes H ha hξ hs hg
  obtain ⟨D,k₃,hD,h₃⟩ := inner_error H ha hξ hs hg
  refine ⟨B+C+D,max (max k₁ k₂) k₃,by positivity,?_⟩
  intro P hk hlt u v hu hv hq
  simp only [max_le_iff] at hk
  have ht := h₁ P hk.1.1 hlt u v hu hv (hq.trans (by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (weight_gt (left P)).le
      (show 1-η ≤ 1 by linarith)))
  rw [← regroup,add_mul,add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (stationary P u v ξ) _).trans
    (add_le_add ?_ (h₃ P hk.2 u v hu hv hq))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (finite P u v ξ) _).trans
    (add_le_add ht (h₂ P hk.1.2 u v hu hv hq))

end QuadraticTwists.Arithmetic.ProductTail
