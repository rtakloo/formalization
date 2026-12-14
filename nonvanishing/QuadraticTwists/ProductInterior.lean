import QuadraticTwists.ProductExterior

/-! # Reduction to 0 < ab < q₁q₂v with the exact modulus constraint -/
noncomputable section
namespace QuadraticTwists.Arithmetic.ProductTail
open Sieve Real Finset DoublePoisson Poisson TraceError Frequency SaddleSum
open scoped Classical

variable (P : Pair) (u v : ℕ) (ξ : ℝ)

def inside :=
  ∑ j ∈ levels (left P) (Joint.second P) v ξ,
    ∑ b ∈ grid (left P) (Joint.second P) v ξ j,
      ∑ z ∈ (activeModes P v j b).filter (fun z => (j+1,z) ∈ candidates (P.D₁.q*P.D₂.q*v)),
        modes P u v j b z

theorem must_keep {j : ℕ} {b z : ℤ × ℤ} (hz : z ∈ activeModes P v j b)
    (hne : modes P u v j b z ≠ 0) (hu : z.1*z.2 < ((P.D₁.q*P.D₂.q*v:ℕ):ℤ)) :
    (j+1,z) ∈ candidates (P.D₁.q*P.D₂.q*v) := by
  have hp := (survivor hz).2.1
  have h₁ := P.D₁.positive
  have h₂ := P.D₂.positive
  have hm := Dyadic.scale_pos b.1
  have hn := Dyadic.scale_pos b.2
  rw [mul_mul_mul_comm] at hp
  have hab : 0 < z.1*z.2 := by
    unfold step at hp
    exact_mod_cast pos_of_mul_pos_right hp (by positivity)
  have hx : (x (j+1,z):ℤ) = z.1*z.2 := by
    simp only [x,← Int.natAbs_mul,Int.natAbs_of_nonneg hab.le]
  have hlt : x (j+1,z) < P.D₁.q*P.D₂.q*v := by exact_mod_cast (hx.trans_lt hu)
  have h0 : z ≠ 0 := by intro e; simp [e] at hab
  rw [modes,ProductPeriod.wave,if_neg h0] at hne
  refine mem_candidates.mpr ⟨Nat.succ_pos _,hab,hlt,Int.natCast_dvd_natCast.mp ?_⟩
  rw [y,Nat.cast_sub hlt.le,hx,Nat.cast_mul,Nat.cast_mul]
  exact (ProductPeriod.support _ _ (left_ne_zero_of_mul hne)).1

theorem inner_error (H : MellinBounds.Inputs) {η ξ A : ℝ}
    (ha : 0 < A) (hξ : 0 < ξ) (hs : ξ ≤ 1/20) (hg : 2*ξ < η) :
    ∃ C k₀ : ℝ, 0 < C ∧ ∀ P : Pair, k₀ ≤ K (left P) →
      ∀ u v : ℕ, 0 < u → 0 < v → (P.D₁.q:ℝ)*P.D₂.q*v ≤ K (left P)^(1-η) →
      ‖stationary P u v ξ - inside P u v ξ‖ ≤ C * K (left P)^(-A) := by
  obtain ⟨U,k₀,hU,h⟩ := exterior_mode H (show 0 < A+8 by linarith)
  have hw := Window.κ_pos
  have hb := constant_pos
  refine ⟨(Window.κ+1)*boxConstant^2*(64*π+3)^2*U,k₀,by positivity,?_⟩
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
  let F := U*K J ^ (-(A+8))
  have hf : 0 ≤ F := by unfold F; positivity
  have card (j : ℕ) (b) (ht : b ∈ grid J L v ξ j) :
      ((activeModes P v j b).card:ℝ) ≤ ((64*π+3)*K J^2)^2 := by
    let C := angular v (Dyadic.scale b.1) (Dyadic.scale b.2) (j+1:ℕ)
    have hc : 0 ≤ C := by unfold C angular; positivity
    have hh : (activeModes P v j b).card ≤ (Frequency.square (8*C)).card := card_filter_le _ _
    refine (Nat.cast_le.mpr hh).trans ((square_bound (by positivity)).trans ?_)
    have hu' : C ≤ 4*π*K J^2 :=
      (angular_upper P hr hg hQ ht).trans (mul_le_mul_of_nonneg_left
        (by rw [← rpow_two]; exact rpow_le_rpow_of_exponent_le hp.le (by norm_num)) (by positivity))
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hu',one_le_pow₀ hp.le (n := 2)]) 2
  rw [stationary,inside,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans (b :=
    ∑ _j ∈ levels J L v ξ, (boxConstant*K J)^2 * (((64*π+3)*K J^2)^2 * F)) ?_ ?_)
  · refine sum_le_sum fun j _ => ?_
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (le_trans (b :=
      ∑ _b ∈ grid J L v ξ j, ((64*π+3)*K J^2)^2 * F) ?_ ?_)
    · refine sum_le_sum fun b hb' => ?_
      rw [sum_filter,← sum_sub_distrib]
      refine (norm_sum_le _ _).trans (le_trans (b := ∑ _z ∈ activeModes P v j b, F) ?_ ?_)
      · refine sum_le_sum fun z hz => ?_
        split
        · simpa using hf
        · rename_i hn
          rw [sub_zero]
          by_cases he : modes P u v j b z = 0
          · simpa [he] using hf
          exact h P hk u v hu ξ η hr hg hQ j b hb' z
            (le_of_not_gt (fun ht => hn (must_keep P u v hz he ht)))
      · rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (card j b hb') hf
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (grid_count v ξ J L j) (by positivity)
  · rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (modulus_count hm) (by positivity)).trans_eq ?_
    unfold F
    rw [show -(A+8) = -A + -(8:ℝ) by ring,Real.rpow_add hk',Real.rpow_neg hk'.le 8,
      show K J^(8:ℝ) = K J^8 by exact_mod_cast Real.rpow_natCast (K J) 8]
    field_simp
    ring

end QuadraticTwists.Arithmetic.ProductTail
