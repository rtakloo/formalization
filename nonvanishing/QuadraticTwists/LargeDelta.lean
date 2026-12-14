import QuadraticTwists.HighAngle
import QuadraticTwists.Transition
import QuadraticTwists.SmallDelta

/-! # Large discriminant in the retained candidate sum
The two angular tails are removed using periodic integration by
parts. In the remaining angular interval the discriminant forces
a positive plane gap. The estimate in the plane is an explicit
separate input.
-/
noncomputable section
namespace QuadraticTwists.Frequency
open Real Arithmetic Arithmetic.Sieve

def PlaneEstimate : Prop :=
  ∀ s : ℝ, 0 < s → ∃ T : ℝ, 0 < T ∧ ∀ J L : Instance, 4 ≤ K J → K J = K L →
    ∀ u : ℕ, 0 < u → ∀ (b : ℤ × ℤ) (C A B t ν : ℝ),
    0 < C → C ≤ 4*π*K J^(3/2:ℝ) → |B| ≤ 8*C →
    K J^2 ≤ (C*sin t)^2 - 4*A*B →
    ‖oscillate (window J L u b) (phase C A B t ν)‖ ≤ T*K J^(-s)

def midCut (x : ℝ) := highCut x + angleCut x - 1

theorem midCut_continuous : Continuous midCut :=
  (highCut_continuous.add angleCut_continuous).sub continuous_const

theorem midCut_bounds (x : ℝ) : 0 ≤ midCut x ∧ midCut x ≤ 1 := by
  by_cases hx : |x| ≤ 4
  · rw [midCut,highCut_one hx,add_comm,add_sub_cancel_right]
    exact angleCut_bounds x
  rw [midCut,angleCut_one (show 1/8 ≤ |x| by linarith),add_sub_cancel_right]
  exact highCut_bounds x

theorem midCut_support {x : ℝ} (hx : midCut x ≠ 0) : 1/16 < |x| ∧ |x| < 8 := by
  constructor
  · by_contra! h
    exact hx (by rw [midCut,angleCut_zero h,highCut_one (by linarith),add_zero,sub_self])
  · by_contra! h
    exact hx (by rw [midCut,highCut_zero h,angleCut_one (by linarith),zero_add,sub_self])

theorem midCut_one {x : ℝ} (hl : 1/8 ≤ |x|) (hu : |x| ≤ 4) : midCut x = 1 := by
  rw [midCut,highCut_one hu,angleCut_one hl,add_sub_cancel_right]

theorem mid_split (K C A B ν : ℝ) (p : ℝ × ℝ) :
    (∫ t in -π..π, ((1-midCut (C*cos t/K):ℝ):ℂ)*Saddle.wave (phase C A B t ν p)) =
      (∫ t in -π..π, ((1-highCut (C*cos t/K):ℝ):ℂ)*Saddle.wave (phase C A B t ν p)) +
      (∫ t in -π..π, ((1-angleCut (C*cos t/K):ℝ):ℂ)*Saddle.wave (phase C A B t ν p)) := by
  have hw : Continuous (fun t => Saddle.wave (phase C A B t ν p)) := by
    unfold Saddle.wave phase
    fun_prop
  have hi (f : ℝ → ℝ) (hf : Continuous f) :
      IntervalIntegrable (fun t => ((1-f (C*cos t/K):ℝ):ℂ)*Saddle.wave (phase C A B t ν p))
        MeasureTheory.volume (-π) π := by
    have hc : Continuous (fun t => f (C*cos t/K)) :=
      hf.comp (by fun_prop : Continuous (fun t => C*cos t/K))
    exact ((Complex.continuous_ofReal.comp (continuous_const.sub hc)).mul hw).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add (hi _ highCut_continuous) (hi _ angleCut_continuous)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  dsimp only [midCut]
  push_cast
  ring

theorem mid_decay {s : ℝ} (hs : 0 < s) :
    ∃ D : ℝ, 0 < D ∧ ∀ K C A B : ℝ, ∀ n : ℕ, ∀ p : ℝ × ℝ,
      4 ≤ K → K/2 ≤ (n:ℝ) → (n:ℝ) ≤ K → 0 < C → C ≤ 4*π*K^(3/2:ℝ) →
      band p →
      ‖∫ t in -π..π, ((1-midCut (C*cos t/K):ℝ):ℂ)*Saddle.wave (phase C A B t n p)‖ ≤
      D*K^(-s) := by
  obtain ⟨D₁,h₁,d₁⟩ := high_decay hs
  obtain ⟨D₂,h₂,d₂⟩ := angle_decay hs
  refine ⟨D₁+D₂,by positivity,?_⟩
  intro K C A B n p hk hl hu hc hC hp
  rw [mid_split,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (d₁ K C A B n p hk hl hu hc hC hp)
    (d₂ K C A B n p hk hl hu hc hC hp))

theorem plane_gap {K C A B t : ℝ} (hk : 0 < K) (hδ : (32*K)^2 ≤ C^2 - 4*A*B)
    (ht : midCut (C*cos t/K) ≠ 0) :
    K^2 ≤ (C*sin t)^2 - 4*A*B := by
  have hu := (midCut_support ht).2
  rw [abs_div,abs_of_pos hk,div_lt_iff₀ hk] at hu
  have hh := pow_le_pow_left₀ (abs_nonneg _) hu.le 2
  rw [sq_abs] at hh
  linarith only [sq_nonneg K,hh,hδ,congrArg (fun r : ℝ => C^2*r) (Real.sin_sq_add_cos_sq t)]

theorem large_decay (I : PlaneEstimate) (H : MellinBounds.Inputs) {s : ℝ} (hs : 0 < s) :
    ∃ D : ℝ, 0 < D ∧ ∀ J L : Instance, 4 ≤ K J → K J = K L →
      ∀ u : ℕ, 0 < u → ∀ (b : ℤ × ℤ) (C A B : ℝ),
      0 < C → C ≤ 4*π*K J^(3/2:ℝ) → |B| ≤ 8*C → (32*K J)^2 ≤ C^2 - 4*A*B →
      ‖Frequency.integral (window J L u b) C A B (Petersson.order J)‖ ≤ D*K J^(-s) := by
  obtain ⟨R,hR,hr⟩ := I s hs
  obtain ⟨S,hS,ha⟩ := mid_decay hs
  obtain ⟨M,hM,hm⟩ := Transition.l1 H
  refine ⟨2*π*R+M*S, by positivity,?_⟩
  intro J L hk he u hu b C A B hc hC hB hδ
  have hj : 0 < K J := by linarith
  have hn := Petersson.order_eq J
  let κ := fun t => midCut (C*cos t/K J)
  have hκ : Continuous κ := midCut_continuous.comp (by fun_prop : Continuous (fun t => C*cos t/K J))
  rw [add_mul,mul_assoc (2*π),mul_assoc M]
  refine Transition.combine (window_continuous J L hu b) (window_compact J L u b)
    hκ (fun _ => midCut_bounds _) (by positivity) (by positivity)
    (hm J L hk he u hu b) ?_ ?_
  · intro t ht
    exact hr J L hk he u hu b _ _ _ t _ hc hC hB (plane_gap hj hδ ht)
  · intro p hp
    exact ha (K J) C A B _ p hk (by linarith) (by linarith) hc hC (window_band J L u b p hp)

end QuadraticTwists.Frequency

namespace QuadraticTwists.SaddleGeometry
open Real Arithmetic Arithmetic.Sieve SaddleSum

theorem large_delta (I : Frequency.PlaneEstimate) (H : MellinBounds.Inputs) :
    ∃ T : ℝ, 0 < T ∧ ∀ J L : Instance, 6 ≤ K J → K J = K L →
      ∀ Q u v : ℕ, 0 < u → ∀ t, Candidate (Q^2*v) t → ∀ b,
      C v t b ≤ 4*π*K J^(3/2:ℝ) → √(M b*N b) ≤ K J^3 →
      |B' Q t b| ≤ 8*C v t b → 32*K J < Δ Q v t b →
      ‖CandidateSum.piece J L Q u v t b‖ ≤ T*K J^(-(5:ℝ)) := by
  obtain ⟨T,hT,h⟩ := Frequency.large_decay I H (by norm_num : (0:ℝ) < 8)
  refine ⟨T,hT,?_⟩
  intro J L hk he Q u v hu t ht b hc hb hB hd
  have hp : 0 < K J := by linarith
  obtain ⟨hc',_,hδ⟩ := discriminant ht b
  have hh := h J L (by linarith) he u hu b _ _ _ hc' hc hB
    ((pow_le_pow_left₀ (by positivity) hd.le 2).trans_eq hδ.symm)
  rw [normalization hu,normalized,← show (Petersson.order J:ℝ) = K J-1 by
    linarith [Petersson.order_eq J],norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  refine (mul_le_mul ((div_le_self (Real.sqrt_nonneg _) (by linarith [Real.two_le_pi])).trans hb)
    ((div_le_self (norm_nonneg _) (by norm_num : 1 ≤ ‖(2:ℂ)‖)).trans hh)
    (by positivity) (by positivity)).trans_eq ?_
  rw [show K J^3 = K J^(3:ℝ) by norm_cast,
    mul_left_comm,← Real.rpow_add hp]
  norm_num

end QuadraticTwists.SaddleGeometry
