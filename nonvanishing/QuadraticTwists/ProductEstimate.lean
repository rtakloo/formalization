import QuadraticTwists.ProductBoxBound
import QuadraticTwists.CharacterUnique
import QuadraticTwists.DivisorGrowth

/-! # Uniform mixed trace under a product-conductor bound (§20.1) -/
noncomputable section
namespace QuadraticTwists.Arithmetic.ProductTail
open Real DoublePoisson Finset TraceError SaddleSum SaddleGeometry Sieve
open MixedTrace (Q Q_pos)
open scoped Classical

theorem count (P : Pair) (v : ℕ) (ξ : ℝ) (t : Triple) :
    ((boxes P v ξ t).card:ℝ) ≤ CandidateSum.bound * (1+log (K (left P)))^2 := by
  let J := left P
  have hk := (weight_gt J).le
  have hl := log_nonneg (show 1 ≤ 1+Window.κ^2 by nlinarith)
  have h₂ := log_pos (show (1:ℝ) < 2 by norm_num)
  have h := log_nonneg hk
  have hw : Window.width (K J) ≤ ((log (1+Window.κ^2)+3)/log 2)*(1+log (K J)) := by
    rw [Window.width,div_mul_eq_mul_div,div_le_div_iff_of_pos_right h₂]
    nlinarith [mul_nonneg hl h]
  have ht : (grid J (Joint.second P) v ξ (t.1-1)).card ≤
      ((Window.indices (K J)) ×ˢ Window.indices (K J)).card := card_filter_le _ _
  rw [card_product,← sq] at ht
  unfold boxes CandidateSum.bound
  rw [← mul_pow]
  refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ((Nat.cast_le.mpr ht).trans ?_)
  rw [Nat.cast_pow]
  refine pow_le_pow_left₀ (by positivity) ((Window.count_indices hk).trans ?_) 2
  unfold Frequency.boxConstant
  change _ ≤ _ * (1+log (K J))
  linarith

theorem integral_bound (H : MellinBounds.Inputs) (F : QuadraticTwists.Active.Fourier)
    {η ξ ε : ℝ} (hs : ξ ≤ 1/20) (hξ : 0 < ξ) (hg : 2*ξ < η) (he : 0 < ε) :
    IntegralBound η ξ ε := by
  obtain ⟨D,k₀,hD,h⟩ := box_bound H F hs hξ hg
  have hb := CandidateSum.bound_pos
  refine ⟨absorb CandidateSum.bound (2*ε)*D,k₀,by unfold absorb; positivity,?_⟩
  intro P hk _ u v hu hv hq t ht
  have hc := count_bound (weight_gt (left P)).le hb.le (by positivity : 0 < 2*ε)
    (count P v ξ t)
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hc
  have hc' := (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans hc
  have hp := zero_lt_one.trans (weight_gt (left P))
  have hf := factor_pos (mem_candidates.mp ht)
  refine (norm_sum_le _ _).trans ((sum_le_sum (h P hk u v hu hv hq t (mem_candidates.mp ht))).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc' (by positivity)).trans_eq ?_
  rw [rpow_add hp,neg_div,rpow_neg hp.le,← sqrt_eq_rpow]
  ring

/-- The implied constant and the weight threshold precede the ordered
pair and the Hecke index. Both conductor orders are included. -/
theorem mixed_trace (A : Formula) (H : FirstMoment.External)
    (hh : SecondStart.Hecke) (F : QuadraticTwists.Active.Fourier)
    {η ε : ℝ} (hη : 0 < η) (he : 0 < ε) :
    ∃ C k₀ : ℝ, 0 < C ∧ ∀ P : Pair, k₀ ≤ K (left P) →
      ∀ r : ℕ, 0 < r → (P.D₁.q:ℝ)*P.D₂.q*r ≤ K (left P)^(1-η) →
        |mixedError P r| ≤ C*K (left P)^(-1/2+ε)*√((P.D₁.q:ℝ)*P.D₂.q*r) := by
  let ξ := min (η/20) (1/40)
  have hs : ξ ≤ 1/20 := (min_le_right _ _).trans (by norm_num)
  have hξ : 0 < ξ := lt_min (by positivity) (by norm_num)
  have hg : 2*ξ < η := by linarith [show ξ ≤ η/20 from min_le_left _ _]
  obtain ⟨C,k₀,hC,h⟩ := pointwise A H hh Cost.divisorBound he hξ hs hg
    (integral_bound H.contour F hs hξ hg (by positivity))
  refine ⟨C,k₀,hC,?_⟩
  intro P hk r hr hq
  rcases lt_or_gt_of_ne (MixedTrace.unequal P classification) with hl|hl
  · have ht := h (MixedTrace.swap P) hk hl r hr (by
      change (P.D₂.q:ℝ)*P.D₁.q*r ≤ K (left P)^(1-η)
      rwa [mul_comm (P.D₂.q:ℝ)])
    rw [MixedTrace.swap_error] at ht
    rw [mul_comm (P.D₁.q:ℝ)]
    exact ht
  · exact h P hk hl r hr hq

end QuadraticTwists.Arithmetic.ProductTail
