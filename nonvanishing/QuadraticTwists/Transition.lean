import QuadraticTwists.RadialDecay
import QuadraticTwists.AngleDecay
import QuadraticTwists.ExteriorSum

/-! # Splitting the angular and radial bounds in the transition region -/
noncomputable section
namespace QuadraticTwists.Frequency.Transition
open Real MeasureTheory Set Arithmetic Arithmetic.Sieve DoublePoisson
open scoped Classical

def square : Set (ℝ × ℝ) :=
  (Icc (log (1/2)) (log 2)) ×ˢ (Icc (log (1/2)) (log 2))

theorem compact : IsCompact square := isCompact_Icc.prod isCompact_Icc

theorem in_square {p : ℝ × ℝ} (hp : band p) : p ∈ square := by
  have h (x : ℝ) (ha : 1/2 ≤ exp x) (hb : exp x ≤ 2) : x ∈ Icc (log (1/2)) (log 2) :=
    ⟨(log_le_iff_le_exp (by norm_num)).mpr ha,(le_log_iff_exp_le (by norm_num)).mpr hb⟩
  exact ⟨h _ hp.1 hp.2.1,h _ hp.2.2.1 hp.2.2.2⟩

theorem l1 (H : MellinBounds.Inputs) :
    ∃ D : ℝ, 0 < D ∧ ∀ J L : Instance, 4 ≤ K J → K J = K L →
      ∀ u : ℕ, 0 < u → ∀ b, (∫ p, ‖window J L u b p‖) ≤ D := by
  obtain ⟨D,hD⟩ := amplitudes H
  let T := square.indicator (fun _ => |D 0|)
  have hi : Integrable T := (integrable_indicator_iff compact.measurableSet).mpr (integrableOn_const.mpr (Or.inr compact.measure_lt_top))
  refine ⟨1+|∫ p, T p|,by positivity,?_⟩
  intro J L hk he u hu b
  obtain ⟨g,hg,_,h⟩ := (hD J L hk he u hu b).2 (1,0) (Or.inl rfl)
  have hW : Integrable (window J L u b) := (window_continuous J L hu b).integrable_of_hasCompactSupport (window_compact J L u b)
  refine (integral_mono hW.norm hi (fun p => ?_)).trans (by linarith [le_abs_self (∫ p, T p)])
  dsimp [T]
  by_cases hw : window J L u b p = 0
  · rw [hw,norm_zero]
    exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
  rw [Set.indicator_of_mem (in_square (window_band J L u b p hw)),← hg]
  exact (h 0 p).trans (le_abs_self _)

variable {W : ℝ × ℝ → ℂ} {C A B ν : ℝ} {κ : ℝ → ℝ}

theorem weighted (hw : Continuous W) (hc : HasCompactSupport W)
    (hκ : Continuous κ) (hb : ∀ t, |κ t| ≤ 1) (C A B ν : ℝ) :
    Integrable (fun p : (ℝ × ℝ) × ℝ => (κ p.2 : ℂ) * spiral W C A B ν p.1 p.2)
      ((volume : Measure (ℝ × ℝ)).prod (volume.restrict (Ioc (-π) π))) := by
  have hi := spiral_integrable W hw hc C A B ν
  apply hi.norm.mono' ((Complex.continuous_ofReal.comp (hκ.comp continuous_snd)).aestronglyMeasurable.mul
    hi.aestronglyMeasurable)
  filter_upwards with p
  rw [Pi.mul_apply,Function.comp_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb p.2)


theorem split (hw : Continuous W) (hc : HasCompactSupport W)
    (hκ : Continuous κ) (hb : ∀ t, 0 ≤ κ t ∧ κ t ≤ 1) (C A B ν : ℝ) :
    Frequency.integral W C A B ν =
      (∫ t in -π..π, (κ t:ℂ) * oscillate W (phase C A B t ν)) +
      ∫ p, W p * ∫ t in -π..π, ((1-κ t:ℝ):ℂ) * Saddle.wave (phase C A B t ν p) := by
  let f := fun (p : ℝ × ℝ) (t : ℝ) => ((1-κ t:ℝ):ℂ) * spiral W C A B ν p t
  have h := weighted hw hc hκ (fun t => by rw [abs_of_nonneg (hb t).1]; exact (hb t).2) C A B ν
  have hf : Integrable (Function.uncurry f)
      ((volume : Measure (ℝ × ℝ)).prod (volume.restrict (Ioc (-π) π))) :=
    weighted hw hc (continuous_const.sub hκ) (fun t => by
      rw [abs_of_nonneg (sub_nonneg.mpr (hb t).2)]
      linarith [(hb t).1]) C A B ν
  have hπ : -π ≤ π := by linarith [pi_pos]
  have hr (p : ℝ × ℝ) :
      W p * (∫ t in -π..π, ((1-κ t:ℝ):ℂ) * Saddle.wave (phase C A B t ν p)) =
      ∫ t in Ioc (-π) π, f p t := by
    rw [intervalIntegral.integral_of_le hπ,← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    unfold f spiral
    ring
  simp_rw [hr]
  rw [integral_integral_swap hf,Frequency.integral,intervalIntegral.integral_of_le hπ,
    intervalIntegral.integral_of_le hπ]
  simp_rw [oscillate,← integral_const_mul]
  refine Eq.trans ?_ (integral_add h.integral_prod_right hf.integral_prod_right)
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  change (∫ p, spiral W C A B ν p t) = (∫ p, (κ t:ℂ) * spiral W C A B ν p t) +
    (∫ p, ((1-κ t:ℝ):ℂ)*spiral W C A B ν p t)
  rw [integral_const_mul,integral_const_mul,Complex.ofReal_sub,Complex.ofReal_one]
  ring



theorem combine (hw : Continuous W) (hc : HasCompactSupport W)
    (hκ : Continuous κ) (hb : ∀ t, 0 ≤ κ t ∧ κ t ≤ 1)
    {R M S : ℝ} (hr : 0 ≤ R) (hs : 0 ≤ S) (hm : (∫ p, ‖W p‖) ≤ M)
    (h₁ : ∀ t, κ t ≠ 0 → ‖oscillate W (phase C A B t ν)‖ ≤ R)
    (h₂ : ∀ p, W p ≠ 0 →
      ‖∫ t in -π..π, ((1-κ t:ℝ):ℂ)*Saddle.wave (phase C A B t ν p)‖ ≤ S) :
    ‖Frequency.integral W C A B ν‖ ≤ 2*π*R + M*S := by
  rw [split hw hc hκ hb]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=R) ?_).trans_eq ?_
    swap
    · rw [abs_of_nonneg (by linarith [pi_pos] : 0 ≤ π - -π)]
      ring
    · intro t _
      by_cases ht : κ t = 0
      · simpa [ht] using hr
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb t).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hb t).2).trans (h₁ t ht)
  · have hi : Integrable W := hw.integrable_of_hasCompactSupport hc
    refine (norm_integral_le_of_norm_le (hi.norm.mul_const S) ?_).trans ?_
    swap
    · rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right hm hs
    · filter_upwards with p
      by_cases hp : W p = 0
      · simp [hp]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (h₂ p hp) (norm_nonneg _)

theorem criterion {Q v c : ℕ} {M N : ℝ} (hc : 0 < c) (hq : 0 < Q)
    (hm : 0 < M) (hn : 0 < N) {a b : ℤ}
    (h : ((Q^2*v:ℕ):ℤ) ≤ a*b) :
    (angular v M N c)^2 ≤ 4*(step M c Q * a)*(step N c Q * b) := by
  have hs := Arithmetic.FiniteTrace.scaled hm hn (by positivity : 0 < (c:ℝ))
    (by positivity : 0 < (Q:ℝ)) (by positivity : 0 ≤ (v:ℝ))
  have hz : (Q:ℝ)^2*v ≤ (a:ℝ)*b := by exact_mod_cast h
  have hd := mul_le_mul_of_nonneg_left hz
    (by unfold step; positivity : 0 ≤ step M c Q * step N c Q)
  linarith only [hs,hd]



/-- Rapid decay up to the equality C² = 4AB. -/
theorem decay (I : RadialIBP) (H : MellinBounds.Inputs) {s : ℝ} (hs : 0 < s) :
    ∃ D : ℝ, 0 < D ∧ ∀ J L : Instance, 4 ≤ K J → K J = K L →
      ∀ u : ℕ, 0 < u → ∀ (b : ℤ × ℤ) (C A B : ℝ),
      0 < C → C ≤ 4*π*K J^(3/2:ℝ) → C^2 ≤ 4*A*B →
      ‖Frequency.integral (window J L u b) C A B (Petersson.order J)‖ ≤ D*K J^(-s) := by
  obtain ⟨R,hR,hr⟩ := radial_decay I H hs
  obtain ⟨S,hS,ha⟩ := angle_decay hs
  obtain ⟨M,hM,hm⟩ := l1 H
  refine ⟨2*π*R+M*S, by positivity,?_⟩
  intro J L hk he u hu b C A B hc hc' ht
  have hj : 0 < K J := by linarith
  have hn := Petersson.order_eq J
  let κ := fun t => angleCut (C*cos t/K J)
  have hκ : Continuous κ := angleCut_continuous.comp (by fun_prop : Continuous (fun t => C*cos t/K J))
  rw [add_mul,mul_assoc (2*π),mul_assoc M]
  refine combine (window_continuous J L hu b) (window_compact J L u b)
    hκ (fun _ => angleCut_bounds _) (by positivity) (by positivity)
    (hm J L hk he u hu b) ?_ ?_
  · intro t h
    refine hr J L hk he u hu b _ _ _ _ _ hc hc' ht ?_
    by_contra! hn'
    apply h
    apply angleCut_zero
    rw [abs_div,abs_of_pos hj,div_le_iff₀ hj]
    linarith
  · intro p hp
    exact ha (K J) C A B _ p hk (by linarith) (by linarith) hc hc' (window_band J L u b p hp)

theorem exterior_bound (I : RadialIBP) (H : MellinBounds.Inputs) : ExteriorBound := by
  intro s hs
  obtain ⟨D,hD,hd⟩ := decay I H (show 0 < s+3 by positivity)
  refine ⟨D,4,hD,?_⟩
  intro J L hk he Q X Y i e u v hu hv j b z hc hC hmn hz
  have hp : 0 < K J := by linarith
  have hq := qpos i
  have ht := criterion (Nat.succ_pos j) hq (Dyadic.scale_pos b.1) (Dyadic.scale_pos b.2) hz
  have hh := hd J L hk he u hu b _ _ _ hc hC ht
  unfold packet
  split
  · rw [norm_zero]; positivity
  · rw [log_form J L hu hv (Nat.succ_pos j) hq b z ‹_›,norm_mul,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_left (by positivity) (p_bound i e _ _ _)).trans ?_
    refine (mul_le_mul ((div_le_self (Real.sqrt_nonneg _) (by linarith [Real.two_le_pi])).trans hmn)
      hh (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [show -(s+3) = -s + -(3:ℝ) by ring, Real.rpow_add hp,
      Real.rpow_neg hp.le 3,show K J ^ (3:ℝ) = K J ^ 3 by exact_mod_cast Real.rpow_natCast (K J) 3]
    field_simp

end QuadraticTwists.Frequency.Transition
