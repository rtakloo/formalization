import QuadraticTwists.ProductAmplitude

/-! # Uniform active and inactive bounds on every retained dyadic box -/
noncomputable section
namespace QuadraticTwists.Arithmetic.ProductTail
open Real DoublePoisson TraceError SaddleSum SaddleGeometry Sieve
open MixedTrace (Q Q_pos)

theorem box_bound (H : MellinBounds.Inputs) (F : QuadraticTwists.Active.Fourier)
    {η ξ : ℝ} (hs : ξ ≤ 1/20) (hξ : 0 < ξ) (hg : 2*ξ < η) :
    ∃ D k₀ : ℝ, 0 < D ∧ ∀ P : Pair, k₀ ≤ K (left P) →
      ∀ u v : ℕ, 0 < u → 0 < v → (P.D₁.q:ℝ)*P.D₂.q*v ≤ K (left P)^(1-η) →
      ∀ t, Candidate (P.D₁.q*P.D₂.q*v) t → ∀ b ∈ boxes P v ξ t,
      ‖piece P u v t b‖ ≤ D*((t.1:ℝ)*√((P.D₁.q:ℝ)*P.D₂.q) /
        SaddleSum.factor (P.D₁.q*P.D₂.q*v) t) / √(K (left P)) := by
  obtain ⟨B,k₁,hB,hd⟩ := QuadraticTwists.Active.local_of_geometry H F
  obtain ⟨W,k₂,hW,hw⟩ := weight_all H
  obtain ⟨k₃,h₃⟩ := lift_geometry hs hξ hg
  obtain ⟨S,hS,hsmall⟩ := small_delta H
  obtain ⟨L,hL,hlarge⟩ := large_delta (Frequency.Plane.estimate H) H
  let D := max (max S L) (unitCost B+W^2)
  have hD : 0 < D := hS.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨D,max (max 6 k₁) (max k₂ k₃),hD,?_⟩
  intro P hk u v hu hv hq t ht b hb
  simp only [max_le_iff] at hk
  obtain ⟨⟨hk₆,hk₁⟩,hk₂,hk₃⟩ := hk
  have hp := weight_gt (left P)
  have hz := period_scale P hv (hq.trans (by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hp.le (show 1-η ≤ 1 by linarith)))
  have ht' := lift_candidate P ht
  have hf := factor_pos ht'
  obtain ⟨hcen,hfreq⟩ := lift_center P ht hb
  obtain ⟨hU,hC,hm⟩ := h₃ P hk₃ v hv hq t ht b hb
  rw [lift_piece P ht.1,← lift_ratio P]
  by_cases ha : SaddleGeometry.Active 32 (K (left P)) (Q P) v (lift P t) b
  · obtain ⟨d⟩ := hd (left P) (Joint.second P) hk₁ rfl (Q P) u v hu _ ht' b hcen hU hC ha
    have hval := value_bound (u := u) (q := Q P) (v := v) (t := lift P t) (b := b)
      (zero_le_one.trans hW) (hw (left P) hk₂) (hw (Joint.second P) hk₂)
    refine (active_bound (by linarith) hB (Q_pos P) ht' hz hu ha d hval).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (by positivity)) (sqrt_nonneg _)
  refine le_trans ?_ (negligible_bound hp.le hD.le (Q_pos P) ht' hz)
  have hpos := zero_lt_one.trans hp
  by_cases hlo : K (left P) ≤ 32 * Δ (Q P) v (lift P t) b
  · have hh := lt_of_not_ge (fun h => ha ⟨hlo,h⟩)
    exact (hlarge (left P) (Joint.second P) hk₆ rfl (Q P) u v hu _ ht' b hC hm hfreq hh).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by positivity))
  exact (hsmall (left P) (Joint.second P) hk₆ rfl (Q P) u v hu _ ht' b hC hm (by linarith)).trans
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (by positivity))

end QuadraticTwists.Arithmetic.ProductTail
