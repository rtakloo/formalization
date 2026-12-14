import QuadraticTwists.ExteriorSum

/-! # Retaining only the stationary candidates in §§6 and 9
The two instances may use arbitrary multiples of their respective
primitive conductors as long as the period Q is common.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.InteriorTrace
open Real DoublePoisson Poisson Sieve TraceError Frequency

variable {η ξ A : ℝ}

/-- The nonzero spectrum at one divisor pair, before the exterior factors.
The bound is uniform over both characters and every common period in range. -/
theorem truncate (T : Formula) (H : MellinBounds.Inputs) (N : Nonstationary)
    (X : ExteriorBound) (hξ : 0 < ξ) (hx : ξ ≤ 1/20) (hg : 2*ξ < η) (ha : 0 < A) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J L : Instance, K₀ ≤ K J → K J = K L →
      ∀ {Q : ℕ} (i : Period Q (Gauss.data J.D)) (e : Period Q (Gauss.data L.D))
        (u v : ℕ), 0 < u → 0 < v → (Q:ℝ)^2*v ≤ K J^(1-η) →
      ‖Window.full J L i e u v - interior J L i e u v ξ‖ ≤ C*K J^(-A) := by
  obtain ⟨D₀,hd⟩ := amplitudes H
  obtain ⟨B,K₁,hB,h₁⟩ := Window.truncate T H hξ hx ha
  obtain ⟨C,K₂,hC,h₂⟩ := frequency_tail N D₀ ha hξ hx hg
  obtain ⟨F,K₃,hF,h₃⟩ := exterior_tail X ha hξ hx hg
  refine ⟨B+C+F,max (max 4 K₁) (max K₂ K₃),by positivity,?_⟩
  intro J L hk he Q i e u v hu hv hs
  obtain ⟨⟨hk',hk₁⟩,hk₂,hk₃⟩ := (show (4 ≤ K J ∧ K₁ ≤ K J) ∧ K₂ ≤ K J ∧ K₃ ≤ K J by
    simpa only [max_le_iff] using hk)
  have hb := hs.trans ((Real.rpow_le_rpow_of_exponent_le (weight_gt J).le
    (by linarith : 1-η ≤ 1)).trans_eq (Real.rpow_one _))
  have hw : Window.Data (K J) Q v ξ :=
    ⟨(weight_gt J).le,by exact_mod_cast qpos i,by exact_mod_cast hv,hb,hx⟩
  have hw₁ := h₁ J L hk₁ he.symm Q _ _ i e rfl rfl
    (Gauss.nat_value J.D) (Gauss.nat_value L.D) u v hu hv hb
  have hw₂ := h₂ J L hk₂ i e u v hv hs (represented D₀ J L i e u v ξ hw (hd J L hk' he u hu)
    (fun j => log_form J L hu hv (Nat.succ_pos j) (qpos i)))
  have hw₃ := h₃ J L hk₃ he i e u v hu hv hs
  rw [add_mul,add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Frequency.finite J L i e u v ξ) _).trans
    (add_le_add ?_ hw₃)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Window.finiteSum J L i e u v ξ) _).trans
    (add_le_add hw₁ hw₂)

def square (J : Instance) (u v : ℕ) (ξ : ℝ) :=
  interior J J (Exterior.period J) (Exterior.period J) u v ξ

def mixed (P : Pair) (u v : ℕ) (ξ : ℝ) :=
  interior (left P) (Joint.second P) (MixedTrace.firstPeriod P) (MixedTrace.secondPeriod P)
    u v ξ

theorem square_truncate (T : Formula) (H : MellinBounds.Inputs) (N : Nonstationary)
    (X : ExteriorBound) (hξ : 0 < ξ) (hx : ξ ≤ 1/20) (hg : 2*ξ < η) (ha : 0 < A) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J →
      ∀ u v : ℕ, 0 < u → 0 < v → (J.D.q:ℝ)^2*v ≤ K J^(1-η) →
      ‖Hyperbola.raw J u v - square J u v ξ‖ ≤ C * K J^(-A) := by
  obtain ⟨C,K₀,hC,h⟩ := truncate T H N X hξ hx hg ha
  exact ⟨C,K₀,hC,fun J hk => h J J hk rfl (Exterior.period J) (Exterior.period J)⟩

theorem mixed_truncate (T : Formula) (H : MellinBounds.Inputs) (N : Nonstationary)
    (X : ExteriorBound) (hξ : 0 < ξ) (hx : ξ ≤ 1/20) (hg : 2*ξ < η) (ha : 0 < A) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ P : Pair, K₀ ≤ K (left P) →
      ∀ u v : ℕ, 0 < u → 0 < v → (MixedTrace.Q P:ℝ)^2*v ≤ K (left P)^(1-η) →
      ‖MixedReduction.raw P u v - mixed P u v ξ‖ ≤ C * K (left P)^(-A) := by
  obtain ⟨C,K₀,hC,h⟩ := truncate T H N X hξ hx hg ha
  exact ⟨C,K₀,hC,fun P hk => h (left P) (Joint.second P) hk rfl
    (MixedTrace.firstPeriod P) (MixedTrace.secondPeriod P)⟩

end QuadraticTwists.Arithmetic.InteriorTrace

namespace QuadraticTwists.Arithmetic.InteriorTrace
open Real DoublePoisson Sieve TraceError Frequency

variable {η ξ A : ℝ}

def squareTotal (J : Instance) (r : ℕ) (ξ : ℝ) :=
  Window.exterior J (fun u v => square J u v ξ) r

def mixedTotal (P : Pair) (r : ℕ) (ξ : ℝ) :=
  Window.exterior (left P) (fun u v => mixed P u v ξ) r

/-- The harmonic square moment with only candidate packets retained. -/
theorem square_uniform (H : SquareTrace.External) (N : Nonstationary) (X : ExteriorBound)
    (hξ : 0 < ξ) (hx : ξ ≤ 1/20) (hg : 2*ξ < η) (ha : 0 < A) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → sign J.F J.D = 1 →
      ∀ r : ℕ, 0 < r → (J.D.q:ℝ)^2*r ≤ K J^(1-η) →
      ‖SquareTrace.moment J r - SquareTrace.main J r - squareTotal J r ξ‖ ≤ C * K J ^ (-A) := by
  have hη : 0 < η := by linarith
  obtain ⟨C,K₁,hC,h₁⟩ := SquareTrace.uniform hη ha H
  obtain ⟨B,K₂,hB,h₂⟩ := square_truncate H.poisson H.first.contour N X hξ hx hg
    (show 0 < A+1 by positivity)
  refine ⟨C+8*π*B,max K₁ K₂,by positivity,?_⟩
  intro J hk hs r hr hq
  have hl := (le_mul_of_one_le_left (Nat.cast_nonneg r)
    (one_le_pow₀ (conductor_ge J.D) (n:=2))).trans hq
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (SquareTrace.nonzero J r) _).trans
    (add_le_add (h₁ J (le_of_max_le_left hk) hs r hr hl) ?_)
  exact FiniteTrace.restrict_sum J J.D.positive hη hq hB (Hyperbola.raw J)
    (fun u v => square J u v ξ) (h₂ J (le_of_max_le_right hk))

/-- Uniform mixed trace with the exact smoothed diagonal still present. -/
theorem mixed_uniform (H : MixedReduction.External) (N : Nonstationary) (X : ExteriorBound)
    (hξ : 0 < ξ) (hx : ξ ≤ 1/20) (hg : 2*ξ < η) (ha : 0 < A) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ P : Pair, K₀ ≤ K (left P) → P.D₂.q < P.D₁.q →
      ∀ r : ℕ, 0 < r → (MixedTrace.Q P:ℝ)^2*r ≤ K (left P)^(1-η) →
      ‖(mixedError P r:ℂ) - MixedTrace.error P r - mixedTotal P r ξ‖ ≤
        C * K (left P) ^ (-A) := by
  obtain ⟨B,K₀,hB,h⟩ := mixed_truncate H.poisson H.first.contour N X hξ hx hg
    (show 0 < A+1 by positivity)
  refine ⟨8*π*B,max 6 K₀,by positivity,?_⟩
  intro P hk hs r hr hq
  rw [MixedTrace.exact_split P Dyadic.partition H.poisson H.first H.hecke
    (le_of_max_le_left hk) hs r hr,add_sub_cancel_right]
  exact FiniteTrace.restrict_sum (left P) (MixedTrace.Q_pos P) (by linarith : 0 < η) hq hB
    (MixedReduction.raw P) (fun u v => mixed P u v ξ) (h P (le_of_max_le_right hk))

/-- The choice of ordered pair precedes the inserted index. -/
theorem both_orders (H : MixedReduction.External) (N : Nonstationary) (X : ExteriorBound)
    (hclass : MixedTrace.Classification)
    (hξ : 0 < ξ) (hx : ξ ≤ 1/20) (hg : 2*ξ < η) (ha : 0 < A) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ P : Pair, K₀ ≤ K (left P) →
      ∃ R : Pair, (R = P ∨ R = MixedTrace.swap P) ∧ R.D₂.q < R.D₁.q ∧
      ∀ r : ℕ, 0 < r → (MixedTrace.Q P:ℝ)^2*r ≤ K (left P)^(1-η) →
      ‖MixedTrace.complexMoment P r - MixedTrace.complexMain P r -
        MixedTrace.error R r - mixedTotal R r ξ‖ ≤ C * K (left P) ^ (-A) := by
  obtain ⟨C,K₀,hC,h⟩ := mixed_uniform H N X hξ hx hg ha
  refine ⟨C,K₀,hC,?_⟩
  intro P hk
  rcases lt_or_gt_of_ne (MixedTrace.unequal P hclass) with hl|hl
  · refine ⟨MixedTrace.swap P,Or.inr rfl,hl,?_⟩
    intro r hr hq
    rw [MixedTrace.real_error P H.first,← MixedTrace.swap_error P r]
    have he : MixedTrace.Q (MixedTrace.swap P) = MixedTrace.Q P := Nat.lcm_comm _ _
    exact h (MixedTrace.swap P) hk hl r hr (by rw [he]; exact hq)
  refine ⟨P,Or.inl rfl,hl,?_⟩
  intro r hr hq
  rw [MixedTrace.real_error P H.first]
  exact h P hk hl r hr hq

end QuadraticTwists.Arithmetic.InteriorTrace
