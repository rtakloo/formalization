import QuadraticTwists.RankWindowJets
import QuadraticTwists.RankTransitionBound
import QuadraticTwists.RankSaddleGeometry
import QuadraticTwists.LargeDelta

/-! # Negligible differentiated candidates, §21.1

A retained box whose discriminant is far from the critical size
contributes nothing.  Both regimes are generic in the amplitude: the
plane estimate needs the mixed derivatives of the window, the small and
large discriminant regimes need its radial test data and its total mass.
All three are supplied for the differentiated window, so the estimates of
§6 carry over with the range of the boxes travelling along.
-/
noncomputable section
namespace QuadraticTwists.Frequency.Rank
open Real MeasureTheory Set Arithmetic DoublePoisson Frequency
open Arithmetic.Sieve (K)
open Arithmetic.MellinBounds (ell)
open Arithmetic.Joint.LogTilt.RankProfile (T)
open DoublePoisson.Dyadic (scale scale_pos)

/-- **The plane estimate for the differentiated window.** -/
theorem plane_estimate (st : DiffTrace.StirlingRatio) (hgs : DiffTrace.GaussianShift)
    (j l : ℕ) (A : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ (D K₀ : ℝ), 0 < D ∧ ∀ J : Instance, K₀ ≤ K J → 1 ≤ T J →
      T J = Real.log (K J * (J.D.q:ℝ)) → 2 ≤ ell J →
      ∀ u : ℕ, 0 < u → ∀ b : ℤ × ℤ, |Real.log ((u:ℝ) * scale b.1)| ≤ A * T J →
        |Real.log (scale b.2)| ≤ A * T J →
      ∀ C X Y t ν : ℝ, 0 < C → C ≤ 4*π*K J^(3/2:ℝ) → |Y| ≤ 8*C →
        K J^2 ≤ (C*Real.sin t)^2 - 4*X*Y →
      ‖oscillate (window J j l u b) (phase C X Y t ν)‖ ≤ D*K J^(-s) := by
  obtain ⟨D,K₁,hD⟩ := window_jets st hgs j l A
  obtain ⟨n,hn⟩ := exists_nat_gt (2*s)
  obtain ⟨P,hP,h⟩ := Plane.iterate D n 0 0 0 0
  refine ⟨P*(4*π)^n,max 4 K₁,by positivity,?_⟩
  intro J hk hT hTe hell u hu b hb1 hb2 C X Y t ν hc hc' hb hg
  obtain ⟨hk4,hk1⟩ := max_le_iff.mp hk
  have hj : 0 < K J := by linarith
  obtain ⟨d⟩ := hD J hk1 hT hTe hell u hu b hb1 hb2
  have hh := h d C X Y t ν (K J^2) hc hb (by positivity) hg
  have h0 : Plane.scale 0 0 (d.f 0 0) = window J j l u b := by
    rw [d.zero]; funext p; simp [Plane.scale,Plane.factor]
  rw [h0] at hh
  refine hh.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hP.le
  refine (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right hc' (sq_nonneg (K J))) n).trans ?_
  rw [mul_div_assoc,show K J^2 = K J^(2:ℝ) by norm_cast,← Real.rpow_sub hj,
    mul_pow,← Real.rpow_mul_natCast hj.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by linarith : (1:ℝ) ≤ K J) (by linarith)) (by positivity)

/-- The radial estimate in the small-discriminant regime. -/
theorem near_radial (I : RadialIBP) (st : DiffTrace.StirlingRatio)
    (hgs : DiffTrace.GaussianShift) (j l : ℕ) (A : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ (D K₀ : ℝ), 0 < D ∧ ∀ J : Instance, K₀ ≤ K J → 1 ≤ T J →
      T J = Real.log (K J * (J.D.q:ℝ)) → 2 ≤ ell J →
      ∀ u : ℕ, 0 < u → ∀ b : ℤ × ℤ, |Real.log ((u:ℝ) * scale b.1)| ≤ A * T J →
        |Real.log (scale b.2)| ≤ A * T J →
      ∀ C X Y t ν : ℝ, 0 < C → C ≤ 4*π*K J^(3/2:ℝ) → 0 ≤ X*Y →
        C^2 - 4*X*Y ≤ (K J/32)^2 → K J/16 ≤ |C*Real.cos t| →
      ‖oscillate (window J j l u b) (phase C X Y t ν)‖ ≤ D*K J^(-s) := by
  obtain ⟨D,K₁,hD⟩ := radial_amplitudes st hgs j l A
  obtain ⟨P,hP,h⟩ := I D (2*s) (by positivity)
  refine ⟨P*(8192*π)^(2*s),max 4 K₁,by positivity,?_⟩
  intro J hk hT hTe hell u hu b hb1 hb2 C X Y t ν hc hh hab hδ ht
  obtain ⟨hk4,hk1⟩ := max_le_iff.mp hk
  have hj : 0 < K J := by linarith
  have hg : Continuous (phase C X Y t ν) := by unfold phase center; fun_prop
  have hz (p : ℝ × ℝ) (n : ℕ) : jets C X Y t ν radialDirection (n+1) p =
      jets C X Y t ν radialDirection 1 p := by
    simp [jets,terms,show center radialDirection = 1 by norm_num [center,radialDirection],
      show radialDirection.1 = 1 from rfl,show radialDirection.2 = 1 from rfl]
  refine (h _ (hD J hk1 hT hTe hell u hu b hb1 hb2) _
    (jet_phase C X Y t ν radialDirection) hg (K J^(1/2:ℝ)/(8192*π)) (by positivity)
    (fun p hp => ⟨Near.derivative hj hc hh hab hδ ht hp,
      fun n => (congrArg abs (hz p n)).le⟩)).trans_eq ?_
  rw [Real.div_rpow (by positivity) (by positivity),← Real.rpow_mul hj.le,
    show (1/2:ℝ)*-(2*s) = -s by ring, Real.rpow_neg (by positivity : 0 ≤ 8192*π),
    div_inv_eq_mul]
  ring

/-- **Rapid decay of a differentiated candidate with small
discriminant.** -/
theorem near_decay (I : RadialIBP) (st : DiffTrace.StirlingRatio)
    (hgs : DiffTrace.GaussianShift) (j l : ℕ) (A : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ (D K₀ : ℝ), 0 < D ∧ ∀ J : Instance, K₀ ≤ K J → 1 ≤ T J →
      T J = Real.log (K J * (J.D.q:ℝ)) → 2 ≤ ell J →
      ∀ u : ℕ, 0 < u → ∀ b : ℤ × ℤ, |Real.log ((u:ℝ) * scale b.1)| ≤ A * T J →
        |Real.log (scale b.2)| ≤ A * T J →
      ∀ C X Y : ℝ, 0 < C → C ≤ 4*π*K J^(3/2:ℝ) → 0 ≤ X*Y →
        C^2 - 4*X*Y ≤ (K J/32)^2 →
      ‖Frequency.integral (window J j l u b) C X Y (Petersson.order J)‖ ≤ D*K J^(-s) := by
  obtain ⟨R,K₁,hR,hr⟩ := near_radial I st hgs j l A hs
  obtain ⟨S,hS,ha⟩ := angle_decay hs
  obtain ⟨M,K₂,hM,hm⟩ := l1 st hgs j l A
  refine ⟨2*π*R+M*S,max 4 (max K₁ K₂),by positivity,?_⟩
  intro J hk hT hTe hell u hu b hb1 hb2 C X Y hc hc' hab hδ
  obtain ⟨hk4,hk1,hk2⟩ := (show 4 ≤ K J ∧ K₁ ≤ K J ∧ K₂ ≤ K J by
    simpa only [max_le_iff] using hk)
  have hj : 0 < K J := by linarith
  have hn := Petersson.order_eq J
  let κ := fun t => angleCut (C*Real.cos t/K J)
  have hκ : Continuous κ :=
    angleCut_continuous.comp (by fun_prop : Continuous (fun t => C*Real.cos t/K J))
  rw [add_mul,mul_assoc (2*π),mul_assoc M]
  refine Transition.combine (window_continuous J hT j l hu b) (window_compact J j l u b)
    hκ (fun _ => angleCut_bounds _) (by positivity) (by positivity)
    (hm J hk2 hT hTe hell u hu b hb1 hb2) ?_ ?_
  · intro t h
    refine hr J hk1 hT hTe hell u hu b hb1 hb2 _ _ _ t _ hc hc' hab hδ ?_
    by_contra! hn'
    apply h
    apply angleCut_zero
    rw [abs_div,abs_of_pos hj,div_le_iff₀ hj]
    linarith
  · intro p hp
    exact ha (K J) C X Y _ p hk4 (by linarith) (by linarith) hc hc'
      (window_band J j l u b p hp)

/-- **Rapid decay of a differentiated candidate with large
discriminant.** -/
theorem large_decay (I : RadialIBP) (st : DiffTrace.StirlingRatio)
    (hgs : DiffTrace.GaussianShift) (j l : ℕ) (A : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ (D K₀ : ℝ), 0 < D ∧ ∀ J : Instance, K₀ ≤ K J → 1 ≤ T J →
      T J = Real.log (K J * (J.D.q:ℝ)) → 2 ≤ ell J →
      ∀ u : ℕ, 0 < u → ∀ b : ℤ × ℤ, |Real.log ((u:ℝ) * scale b.1)| ≤ A * T J →
        |Real.log (scale b.2)| ≤ A * T J →
      ∀ C X Y : ℝ, 0 < C → C ≤ 4*π*K J^(3/2:ℝ) → |Y| ≤ 8*C →
        (32*K J)^2 ≤ C^2 - 4*X*Y →
      ‖Frequency.integral (window J j l u b) C X Y (Petersson.order J)‖ ≤ D*K J^(-s) := by
  obtain ⟨R,K₁,hR,hr⟩ := plane_estimate st hgs j l A hs
  obtain ⟨S,hS,ha⟩ := mid_decay hs
  obtain ⟨M,K₂,hM,hm⟩ := l1 st hgs j l A
  refine ⟨2*π*R+M*S,max 4 (max K₁ K₂),by positivity,?_⟩
  intro J hk hT hTe hell u hu b hb1 hb2 C X Y hc hC hB hδ
  obtain ⟨hk4,hk1,hk2⟩ := (show 4 ≤ K J ∧ K₁ ≤ K J ∧ K₂ ≤ K J by
    simpa only [max_le_iff] using hk)
  have hj : 0 < K J := by linarith
  have hn := Petersson.order_eq J
  let κ := fun t => midCut (C*Real.cos t/K J)
  have hκ : Continuous κ :=
    midCut_continuous.comp (by fun_prop : Continuous (fun t => C*Real.cos t/K J))
  rw [add_mul,mul_assoc (2*π),mul_assoc M]
  refine Transition.combine (window_continuous J hT j l hu b) (window_compact J j l u b)
    hκ (fun _ => midCut_bounds _) (by positivity) (by positivity)
    (hm J hk2 hT hTe hell u hu b hb1 hb2) ?_ ?_
  · intro t ht
    exact hr J hk1 hT hTe hell u hu b hb1 hb2 _ _ _ t _ hc hC hB (plane_gap hj hδ ht)
  · intro p hp
    exact ha (K J) C X Y _ p hk4 (by linarith) (by linarith) hc hC
      (window_band J j l u b p hp)

end QuadraticTwists.Frequency.Rank
