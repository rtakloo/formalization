import QuadraticTwists.ProductMode

/-! # Uniform removal of nonstationary frequencies with unequal conductors -/
noncomputable section
namespace QuadraticTwists.Arithmetic.ProductTail
open Sieve Real Finset DoublePoisson Poisson TraceError Frequency
open scoped Classical

variable (P : Pair) (u v : ℕ) (ξ : ℝ)

def activeModes (P : Pair) (v j : ℕ) (b : ℤ × ℤ) :=
  retained (angular v (Dyadic.scale b.1) (Dyadic.scale b.2) (j+1:ℕ))
    (step (Dyadic.scale b.1) (j+1:ℕ) P.D₁.q) (step (Dyadic.scale b.2) (j+1:ℕ) P.D₂.q)

def stationary :=
  ∑ j ∈ levels (left P) (Joint.second P) v ξ,
    ∑ b ∈ grid (left P) (Joint.second P) v ξ j,
      ∑ z ∈ activeModes P v j b, modes P u v j b z

theorem grid_count (J L : Instance) (j : ℕ) :
    ((grid J L v ξ j).card:ℝ) ≤ (boxConstant*K J)^2 := by
  have hk := weight_gt J
  have hp := zero_lt_one.trans hk
  have hl := log_nonneg (show 1 ≤ 1+Window.κ^2 by nlinarith)
  have h₂ := log_pos (show (1:ℝ) < 2 by norm_num)
  have hw : Window.width (K J) ≤ ((log (1+Window.κ^2)+3)/log 2)*K J := by
    rw [Window.width,div_mul_eq_mul_div,div_le_div_iff_of_pos_right h₂]
    nlinarith [Real.log_le_sub_one_of_pos hp]
  have hh : (grid J L v ξ j).card ≤ ((Window.indices (K J)) ×ˢ (Window.indices (K J))).card :=
    card_filter_le _ _
  rw [card_product,← sq] at hh
  refine (Nat.cast_le.mpr hh).trans ?_
  rw [Nat.cast_pow]
  refine pow_le_pow_left₀ (by positivity) ((Window.count_indices hk.le).trans ?_) 2
  unfold boxConstant
  linarith

theorem eliminate_modes (H : MellinBounds.Inputs) {η ξ A : ℝ}
    (ha : 0 < A) (hξ : 0 < ξ) (hs : ξ ≤ 1/20) (hg : 2*ξ < η) :
    ∃ C k₀ : ℝ, 0 < C ∧ ∀ P : Pair, k₀ ≤ K (left P) →
      ∀ u v : ℕ, 0 < u → 0 < v → (P.D₁.q:ℝ)*P.D₂.q*v ≤ K (left P)^(1-η) →
      ‖finite P u v ξ - stationary P u v ξ‖ ≤ C * K (left P)^(-A) := by
  obtain ⟨D₀,hd⟩ := amplitudes H
  obtain ⟨U,k₀,hU,h⟩ := eliminate Directions.direct D₀ (show 0 < A+4 by linarith)
    (show ξ < η by linarith)
  have hw := Window.κ_pos
  have hb := constant_pos
  refine ⟨(Window.κ+1)*boxConstant^2*U,max 4 k₀,by positivity,?_⟩
  intro P hk u v hu hv hQ
  let J := left P
  let L := Joint.second P
  have hp := weight_gt J
  have hk' := zero_lt_one.trans hp
  have hr : Range J L v ξ := by
    refine ⟨rfl,hv,hQ.trans ?_,hs⟩
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp.le
      (show 1-η ≤ 1 by linarith)
  have hq : 1 ≤ (J.D.q:ℝ) := by exact_mod_cast J.D.positive
  have hl : 1 ≤ (L.D.q:ℝ) := by exact_mod_cast L.D.positive
  have hm : Window.Data (K J) (√((J.D.q:ℝ)*L.D.q)) v ξ :=
    ⟨hp.le,one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hq hl),by exact_mod_cast hv,
     by rw [sq_sqrt (by positivity)]; exact hr.prod,hs⟩
  let U₁ := U*K J ^ (-(A+4))
  have hU₁ : 0 ≤ U₁ := by unfold U₁; positivity
  have per (j : ℕ) (b : ℤ × ℤ) (hb' : b ∈ grid J L v ξ j) :
      ‖(∑' z, modes P u v j b z) - ∑ z ∈ activeModes P v j b, modes P u v j b z‖ ≤ U₁ := by
    obtain ⟨X,Y,hsc,_,he,hx,hy⟩ := balanced (scales hr hg hQ hb')
    have ht := mode_data P hr hb' hu (hd J L (max_le_iff.mp hk).1 rfl u hu b)
    have ht' : Representation D₀ (K J) (angular v X Y (j+1:ℕ))
        (step X (j+1:ℕ) (√((J.D.q:ℝ)*L.D.q))) (step Y (j+1:ℕ) (√((J.D.q:ℝ)*L.D.q)))
        (modes P u v j b) := by rw [he,hx,hy]; exact ht
    have ht₀ := (h _ (max_le_iff.mp hk).2 _ _ _ _ _ hsc _ ht').2
    rw [he,hx,hy] at ht₀
    exact ht₀
  rw [finite,stationary,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ levels J L v ξ, (boxConstant*K J)^2 * U₁ := by
      apply sum_le_sum
      intro j _
      rw [← sum_sub_distrib]
      apply (norm_sum_le _ _).trans
      apply (sum_le_sum (per j)).trans
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (grid_count v ξ J L j) hU₁
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_right (modulus_count hm)
        (show 0 ≤ (boxConstant*K J)^2 * U₁ by positivity)).trans_eq
      unfold U₁
      change _ = _ * K J ^ (-A)
      rw [show -(A+4) = -A + -(4:ℝ) by ring, Real.rpow_add hk',Real.rpow_neg hk'.le 4,
        show K J^(4:ℝ) = K J^4 by exact_mod_cast Real.rpow_natCast (K J) 4]
      field_simp
      ring

end QuadraticTwists.Arithmetic.ProductTail
