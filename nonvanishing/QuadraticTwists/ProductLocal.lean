import QuadraticTwists.ProductLift

/-! # Local Fourier data from geometric hypotheses alone -/
noncomputable section
namespace QuadraticTwists.Active
open Real Arithmetic Arithmetic.Sieve SaddleGeometry SaddleSum

theorem local_of_geometry (H : MellinBounds.Inputs) (F : Fourier) :
    ∃ B K₀ : ℝ, 32 ≤ B ∧ ∀ J L : Instance, K₀ ≤ K J → K J = K L →
    ∀ Q u v : ℕ, 0 < u → ∀ t, Candidate (Q^2*v) t → ∀ b : Grid,
      |center Q t b| ≤ 2 → 1 ≤ U Q t b → C v t b ≤ 4*π*K J^(3/2:ℝ) →
      SaddleGeometry.Active 32 (K J) Q v t b → Nonempty (LocalData B J L Q u v t b) := by
  obtain ⟨D,R,hR,h⟩ := profile_jets H
  obtain ⟨O,ho,hw⟩ := Active.omit R |D 0 0| hR (abs_nonneg _)
  obtain ⟨E,he,hf⟩ := fresnel F D R
  obtain ⟨P,hp,hκ⟩ := Frequency.positiveCut_lip
  obtain ⟨B,K₀,hB,hb⟩ := assemble P O E hp ho he hκ
  refine ⟨B,max 4 K₀,hB,?_⟩
  intro J L hk hj Q u v hu t ht b hcen hu' hc ha
  obtain ⟨hk₄,h₀⟩ := max_le_iff.mp hk
  have hi : SmoothFamily (SaddleGeometry.profile J L Q u t b) D R :=
    h J L hk₄ hj Q u hu t b hcen
  obtain ⟨hd,hu''⟩ := delta_le ht b
  have arc := Saddle.arcData (geom ht b) (sign_choice t)
  have hn : (Petersson.order J:ℝ) = K J-1 := by linarith [Petersson.order_eq J]
  have hcut := hw _ hi.continuous hi.support (profile_bound hi)
    (K J) (C v t b) (signOf t) (U Q t b) (Petersson.order J)
    hk₄ (by linarith) (by linarith) arc.pc hc
  have ht' : ‖normalized J L Q u v t b - Saddle.ShortArc.angular Frequency.positiveCut
      (K J-1) (C v t b) (2*signOf t*U Q t b) (fourier (Active.radial
        (SaddleGeometry.profile J L Q u t b) (signOf t) (U Q t b)))‖ ≤ O*K J^(-(4:ℝ)) := by
    rw [as_quadratic ht hu]
    rw [hn] at hcut
    exact hcut
  have hresult := hb (K J) _ _ _ (K J-1) _ _ _ _ h₀ hk₄ (by linarith) (by linarith)
    (by linarith [ha.1]) ha.2 hd hc hu' hu'' arc hi.continuous hi.support
    (hf _ hi _ _ _ _ (sign_choice t) hu' (by linarith) arc.pd) ht'
  rw [profile_zero ht hu J L b] at hresult
  exact hresult

end QuadraticTwists.Active

namespace QuadraticTwists.Arithmetic.ProductTail
open Real Finset DoublePoisson Poisson TraceError SaddleSum SaddleGeometry Sieve
open MixedTrace (Q firstPeriod secondPeriod)
variable (P : Pair) {v : ℕ} {t : Triple} {b : Grid} {η ξ : ℝ}

theorem lift_a :
    A (Q P) (lift P t) b = Frequency.step (M b) t.1 P.D₁.q * t.2.1 := by
  unfold A
  rw [← freq_eq]
  exact step_stretch (firstPeriod P) _ _ _

theorem lift_b :
    B' (Q P) (lift P t) b = Frequency.step (N b) t.1 P.D₂.q * t.2.2 := by
  unfold B'
  rw [← freq_eq]
  exact step_stretch (secondPeriod P) _ _ _

theorem lift_center (ht : Candidate (P.D₁.q*P.D₂.q*v) t) (hb : b ∈ boxes P v ξ t) :
    |center (Q P) (lift P t) b| ≤ 2 ∧ |B' (Q P) (lift P t) b| ≤ 8*C v (lift P t) b := by
  have hz := (mem_filter.mp hb).2.2
  rw [activeModes,Nat.sub_add_cancel ht.1] at hz
  obtain ⟨hr,_,ha,hb'⟩ := Frequency.survivor hz
  rw [Frequency.R,Frequency.radius] at hr
  change max |Frequency.step (M b) t.1 P.D₁.q * t.2.1|
    |Frequency.step (N b) t.1 P.D₂.q * t.2.2| < 8*C v (lift P t) b at hr
  rw [← lift_a,← lift_b] at hr
  refine ⟨?_,((le_max_right _ _).trans_lt hr).le⟩
  have hp := freq_pos (lift_candidate P ht) b
  have hp₁ := abs_pos.mpr (left_ne_zero_of_mul hp.ne')
  have hp₂ := abs_pos.mpr (right_ne_zero_of_mul hp.ne')
  have hu : |B' (Q P) (lift P t) b| / |A (Q P) (lift P t) b| < 8 :=
    (div_lt_iff₀ hp₁).mpr (by rw [lift_a,lift_b]; exact hb')
  have hv : |A (Q P) (lift P t) b| / |B' (Q P) (lift P t) b| < 8 :=
    (div_lt_iff₀ hp₂).mpr (by rw [lift_a,lift_b]; exact ha)
  have h₁ := (Real.log_le_log (div_pos hp₂ hp₁) hu.le).trans log_eight
  have h₂ := (Real.log_le_log (div_pos hp₁ hp₂) hv.le).trans log_eight
  rw [Real.log_div hp₂.ne' hp₁.ne'] at h₁
  rw [Real.log_div hp₁.ne' hp₂.ne'] at h₂
  rw [center,Saddle.z0,← Real.log_abs,abs_div (B' (Q P) (lift P t) b) (A (Q P) (lift P t) b),Real.log_div hp₂.ne' hp₁.ne']
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem lift_geometry (hs : ξ ≤ 1/20) (hξ : 0 < ξ) (hg : 2*ξ < η) :
    ∃ k₀ : ℝ, ∀ P : Pair, k₀ ≤ K (left P) → ∀ v : ℕ, 0 < v →
      (P.D₁.q:ℝ)*P.D₂.q*v ≤ K (left P)^(1-η) →
      ∀ t, Candidate (P.D₁.q*P.D₂.q*v) t → ∀ b ∈ boxes P v ξ t,
        1 ≤ U (Q P) (lift P t) b ∧ C v (lift P t) b ≤ 4*π*K (left P)^(3/2:ℝ) ∧
        √(M b*N b) ≤ K (left P)^3 := by
  obtain ⟨k₀,h⟩ := Filter.eventually_atTop.mp (Frequency.unit_spacing (show ξ < η by linarith))
  refine ⟨k₀,?_⟩
  intro P hk v hv hq t ht b hb
  have hp := weight_gt (left P)
  have hk' := zero_lt_one.trans hp
  have hr : Range (left P) (Joint.second P) v ξ := by
    refine ⟨rfl,hv,hq.trans ?_,hs⟩
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hp.le (show 1-η ≤ 1 by linarith)
  have hgrid := (mem_filter.mp hb).1
  have hsc := scales hr hg hq hgrid
  have hc := angular_upper P hr hg hq hgrid
  rw [Nat.sub_add_cancel ht.1] at hc hsc
  refine ⟨?_,hc,?_⟩
  · obtain ⟨X,Y,hxy,_,_,hx,hy⟩ := Frequency.balanced hsc
    obtain ⟨ha,hb⟩ := h _ hk _ _ _ _ _ hxy
    rw [hx] at ha
    rw [hy] at hb
    rw [U,lift_a,lift_b,mul_mul_mul_comm]
    exact one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le ha hb)
      (by exact_mod_cast (show (1:ℤ) ≤ t.2.1*t.2.2 from ht.2.1)))
  · have hh := (criterion hr).mp hgrid
    simp only [drop,not_or,not_le] at hh
    have hu := rpow_le_rpow_of_exponent_le hp.le (show ξ ≤ 1 by linarith)
    rw [rpow_one] at hu
    have top {a : ℝ} (ha : a ≤ K (left P)^2) : a*K (left P)^ξ ≤ K (left P)^3 :=
      (mul_le_mul ha hu (by positivity) (by positivity)).trans_eq (by ring)
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [sq]
    exact mul_le_mul (hh.1.le.trans (top (sizes hr).1))
      (hh.2.1.le.trans (top (sizes hr).2.1)) (pn b).le (by positivity)

end QuadraticTwists.Arithmetic.ProductTail
