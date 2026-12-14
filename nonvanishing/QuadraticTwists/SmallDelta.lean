import QuadraticTwists.Transition
import QuadraticTwists.RadialDirect
import QuadraticTwists.SaddleGeometry

/-! # Rapid decay for candidates with small discriminant
The radial argument at the transition extends inside the candidate
region. The angular cutoff gives a gap of order K² in the difference
of squares, so the radial derivative remains large when Δ < K/32. -/
noncomputable section
namespace QuadraticTwists.Frequency.Near
open Real Arithmetic Arithmetic.Sieve

variable {C A B k : ℝ}

/-- AM–GM at 2√(AB) instead of C. The loss is twice the squared
discriminant in the estimate for the angular projection. -/
theorem tangent (hc : 0 < C) (hab : 0 ≤ A*B) (t : ℝ)
    {p : ℝ × ℝ} (hp : band p) (h : C^2 - 4*A*B ≤ (C*cos t)^2/4) :
    (C*cos t)^2/2 ≤ 4*C * |terms C A B t radialDirection p 1| := by
  let w := 2 * √(A*B)
  have he : w^2 = 4*A*B := by
    rw [show w = 2 * √(A*B) from rfl, mul_pow, Real.sq_sqrt hab]
    ring
  have h₁ := radial_amgm he.le p
  have h₂ := abs_sub_abs_le_abs_sub (A * exp p.1 + B * exp p.2) (C*sin t * exp (center p))
  rw [abs_sub_comm,abs_mul,abs_mul,abs_of_pos hc,abs_of_pos (Real.exp_pos _)] at h₂
  have h₃ : (C*cos t)^2/2 ≤ 2*C * (w - C*|sin t|) := by
    have hu : (cos t)^2 ≤ 2 * (1 - |sin t|) := by
      nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (1-|sin t|),sq_abs (sin t)]
    have hw : C*(C-w) ≤ C^2 - w^2 ∨ C ≤ w := by
      rcases le_total w C with hh|hh
      · left
        nlinarith [mul_nonneg (show 0 ≤ w by unfold w; positivity) (sub_nonneg.mpr hh)]
      · exact Or.inr hh
    rcases hw with hw|hw
    · linarith only [he,h,hw,mul_le_mul_of_nonneg_left hu (sq_nonneg C)]
    · linarith only [sq_nonneg (C*cos t),mul_le_mul_of_nonneg_left hw hc.le,
        mul_le_mul_of_nonneg_left hu (sq_nonneg C)]
  have hz : 0 ≤ w - C*|sin t| :=
    nonneg_of_mul_nonneg_right (le_trans (by positivity) h₃) (by positivity)
  have h₄ : (w - C*|sin t|) * (1/2) ≤ |terms C A B t radialDirection p 1| := by
    refine (mul_le_mul_of_nonneg_left (radial_center hp) hz).trans ?_
    rw [terms,show center radialDirection = 1 by norm_num [center,radialDirection]]
    simp only [radialDirection,pow_one,one_mul,mul_one,sub_sub]
    linarith only [h₁,h₂]
  linarith only [h₃,mul_le_mul_of_nonneg_left h₄ hc.le]

theorem derivative {t : ℝ} (hk : 0 < k) (hc : 0 < C)
    (hh : C ≤ 4*π*k^(3/2:ℝ)) (hab : 0 ≤ A*B)
    (hδ : C^2 - 4*A*B ≤ (k/32)^2) (ht : k/16 ≤ |C*cos t|)
    {p : ℝ × ℝ} (hp : band p) :
    k^(1/2:ℝ)/(8192*π) ≤ |terms C A B t radialDirection p 1| := by
  have h := pow_le_pow_left₀ (by positivity) ht 2
  rw [sq_abs] at h
  have hg := tangent hc hab t hp (by linarith only [h,hδ])
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < k^(3/2:ℝ))
  rw [← Real.rpow_add hk,show (1/2:ℝ)+3/2 = 2 by norm_num,Real.rpow_two]
  linarith only [h,hg,mul_le_mul_of_nonneg_right hh
    (abs_nonneg (terms C A B t radialDirection p 1))]

theorem radial (H : MellinBounds.Inputs) {s : ℝ} (hs : 0 < s) :
    ∃ D : ℝ, 0 < D ∧ ∀ J L : Instance, 4 ≤ K J → K J = K L →
      ∀ u : ℕ, 0 < u → ∀ (b : ℤ × ℤ) (C A B t ν : ℝ),
      0 < C → C ≤ 4*π*K J^(3/2:ℝ) → 0 ≤ A*B → C^2 - 4*A*B ≤ (K J/32)^2 →
      K J/16 ≤ |C*cos t| →
      ‖oscillate (window J L u b) (phase C A B t ν)‖ ≤ D*K J^(-s) := by
  obtain ⟨D,hD⟩ := radial_amplitudes H
  obtain ⟨P,hP,h⟩ := Radial.direct D (2*s) (by positivity)
  refine ⟨P*(8192*π)^(2*s),by positivity,?_⟩
  intro J L hk he u hu b C A B t ν hc hh hab hδ ht
  have hj : 0 < K J := by linarith
  have hg : Continuous (phase C A B t ν) := by unfold phase center; fun_prop
  have hz (p : ℝ × ℝ) (n : ℕ) : jets C A B t ν radialDirection (n+1) p =
      jets C A B t ν radialDirection 1 p := by
    simp [jets,terms,show center radialDirection = 1 by norm_num [center,radialDirection],
      show radialDirection.1 = 1 from rfl,show radialDirection.2 = 1 from rfl]
  refine (h _ (hD J L hk he u hu b) _ (jet_phase C A B t ν radialDirection) hg
    (K J^(1/2:ℝ)/(8192*π)) (by positivity)
    (fun p hp => ⟨derivative hj hc hh hab hδ ht hp,fun n => (congrArg abs (hz p n)).le⟩)).trans_eq ?_
  rw [Real.div_rpow (by positivity) (by positivity),← Real.rpow_mul hj.le,
    show (1/2:ℝ)*-(2*s) = -s by ring, Real.rpow_neg (by positivity : 0 ≤ 8192*π),
    div_inv_eq_mul]
  ring


theorem decay (H : MellinBounds.Inputs) {s : ℝ} (hs : 0 < s) :
    ∃ D : ℝ, 0 < D ∧ ∀ J L : Instance, 4 ≤ K J → K J = K L →
      ∀ u : ℕ, 0 < u → ∀ (b : ℤ × ℤ) (C A B : ℝ),
      0 < C → C ≤ 4*π*K J^(3/2:ℝ) → 0 ≤ A*B → C^2 - 4*A*B ≤ (K J/32)^2 →
      ‖Frequency.integral (window J L u b) C A B (Petersson.order J)‖ ≤ D*K J^(-s) := by
  obtain ⟨R,hR,hr⟩ := radial H hs
  obtain ⟨S,hS,ha⟩ := angle_decay hs
  obtain ⟨M,hM,hm⟩ := Transition.l1 H
  refine ⟨2*π*R+M*S, by positivity,?_⟩
  intro J L hk he u hu b C A B hc hc' hab hδ
  have hj : 0 < K J := by linarith
  have hn := Petersson.order_eq J
  let κ := fun t => angleCut (C*cos t/K J)
  have hκ : Continuous κ := angleCut_continuous.comp (by fun_prop : Continuous (fun t => C*cos t/K J))
  rw [add_mul,mul_assoc (2*π),mul_assoc M]
  refine Transition.combine (window_continuous J L hu b) (window_compact J L u b)
    hκ (fun _ => angleCut_bounds _) (by positivity) (by positivity)
    (hm J L hk he u hu b) ?_ ?_
  · intro t h
    refine hr J L hk he u hu b _ _ _ _ _ hc hc' hab hδ ?_
    by_contra! hn'
    apply h
    apply angleCut_zero
    rw [abs_div,abs_of_pos hj,div_le_iff₀ hj]
    linarith
  · intro p hp
    exact ha (K J) C A B _ p hk (by linarith) (by linarith) hc hc' (window_band J L u b p hp)

end QuadraticTwists.Frequency.Near

namespace QuadraticTwists.SaddleGeometry
open Real Arithmetic Arithmetic.Sieve SaddleSum

theorem discriminant {Q v : ℕ} {t : Triple} (ht : Candidate (Q^2*v) t) (b : Grid) :
    0 < C v t b ∧ 0 ≤ A Q t b * B' Q t b ∧
    C v t b ^ 2 - 4 * A Q t b * B' Q t b = Δ Q v t b ^ 2 := by
  have h := geom ht b
  have ha := Saddle.arcData h (Or.inl rfl : (1:ℝ) = 1 ∨ (1:ℝ) = -1)
  have hU : 0 < U Q t b := by
    have hl := h.pL
    have hx := h.px
    linarith only [h.radial,show 0 < length Q t b * √(x t:ℝ) by positivity]
  have hab : 0 ≤ A Q t b * B' Q t b := (Real.sqrt_pos.mp hU).le
  refine ⟨ha.pc,hab,?_⟩
  have hu : U Q t b ^ 2 = A Q t b * B' Q t b := Real.sq_sqrt hab
  linarith only [ha.eq,hu]

theorem small_delta (H : MellinBounds.Inputs) :
    ∃ T : ℝ, 0 < T ∧ ∀ J L : Instance, 6 ≤ K J → K J = K L →
      ∀ Q u v : ℕ, 0 < u → ∀ t, Candidate (Q^2*v) t → ∀ b,
      C v t b ≤ 4*π*K J^(3/2:ℝ) → √(M b*N b) ≤ K J^3 → Δ Q v t b < K J/32 →
      ‖CandidateSum.piece J L Q u v t b‖ ≤ T*K J^(-(5:ℝ)) := by
  obtain ⟨T,hT,h⟩ := Frequency.Near.decay H (by norm_num : (0:ℝ) < 8)
  refine ⟨T,hT,?_⟩
  intro J L hk he Q u v hu t ht b hc hb hd
  have hp : 0 < K J := by linarith
  obtain ⟨hc',hab,hδ⟩ := discriminant ht b
  have hh := h J L (by linarith) he u hu b _ _ _ hc' hc hab
    (hδ.le.trans (pow_le_pow_left₀ (delta_pos ht b).le hd.le 2))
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
