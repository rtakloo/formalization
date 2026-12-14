import QuadraticTwists.LogCoordinates
import QuadraticTwists.Amplitude
import QuadraticTwists.Localization
import QuadraticTwists.MixedReduction

/-! # A finite expression for the second moments, to arbitrary precision
The cutoffs in all four sums are explicit. The remaining integrals
have nonzero frequencies of the same sign. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.FiniteTrace
open Real Finset Sieve TraceError DoublePoisson Poisson Frequency

variable {η ξ A : ℝ}

theorem restrict_sum (J : Instance) {Q r : ℕ} (hQ : 0 < Q) (hη : 0 < η)
    (hr : (Q:ℝ)^2*r ≤ K J^(1-η)) {C : ℝ} (hC : 0 < C)
    (f g : ℕ → ℕ → ℂ) (h : ∀ u v : ℕ, 0 < u → 0 < v → (Q:ℝ)^2*v ≤ K J^(1-η) →
      ‖f u v - g u v‖ ≤ C * K J^(-(A+1))) :
    ‖Window.exterior J f r - Window.exterior J g r‖ ≤ 8*π*C * K J^(-A) := by
  let g' := fun u v : ℕ => if (Q:ℝ)^2*v ≤ K J^(1-η) then g u v else f u v
  have he : Window.exterior J g r = Window.exterior J g' r := by
    apply sum_congr rfl
    intro u _
    have hu := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.div_le_self r u))
      (sq_nonneg (Q:ℝ))).trans hr
    simp [g',hu]
  have hs := hr.trans ((Real.rpow_le_rpow_of_exponent_le (weight_gt J).le
    (by linarith : 1-η ≤ 1)).trans_eq (Real.rpow_one _))
  rw [he]
  refine Window.summed J hQ hs hC f g' ?_
  intro u v hu hv _
  dsimp [g']
  split
  · exact h u v hu hv ‹_›
  · rw [sub_self,norm_zero]
    have hk := weight_gt J
    positivity

def square (J : Instance) (r : ℕ) (ξ : ℝ) :=
  Window.exterior J (fun u v => Frequency.finite J J (Exterior.period J)
    (Exterior.period J) u v ξ) r

def mixed (P : Pair) (r : ℕ) (ξ : ℝ) :=
  Window.exterior (left P) (fun u v => Frequency.finite (left P) (Joint.second P)
    (MixedTrace.firstPeriod P) (MixedTrace.secondPeriod P) u v ξ) r

theorem summed (hξ : 0 < ξ) (hx : ξ ≤ 1/20) (hg : 2*ξ < η) (ha : 0 < A)
    (N : Nonstationary) (H : MellinBounds.Inputs) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J L : Instance, K₀ ≤ K J → K J = K L →
      ∀ {Q : ℕ} {D E : Primitive} (i : Period Q D) (e : Period Q E)
        (r : ℕ), (Q:ℝ)^2*r ≤ K J^(1-η) →
      ‖Window.exterior J (fun u v => Window.finiteSum J L i e u v ξ) r -
        Window.exterior J (fun u v => Frequency.finite J L i e u v ξ) r‖ ≤ C * K J ^ (-A) := by
  obtain ⟨D₀,h₁⟩ := amplitudes H
  obtain ⟨C,K₂,hC,h₂⟩ := frequency_tail N D₀ (show 0 < A+1 by positivity) hξ hx hg
  refine ⟨8*π*C,max 4 K₂,by positivity,?_⟩
  intro J L hk he Q D E i e r hr
  have hη : 0 < η := by linarith
  apply restrict_sum J (qpos i) hη hr hC
  intro u v hu hv hs
  have hb := hs.trans ((Real.rpow_le_rpow_of_exponent_le (weight_gt J).le
    (by linarith : 1-η ≤ 1)).trans_eq (Real.rpow_one _))
  have hw : Window.Data (K J) Q v ξ :=
    ⟨(weight_gt J).le,by exact_mod_cast qpos i,by exact_mod_cast hv,hb,hx⟩
  have hb' := h₁ J L (le_of_max_le_left hk) he u hu
  exact h₂ J L (le_of_max_le_right hk) i e u v hv hs
    (represented D₀ J L i e u v ξ hw hb' (fun j => log_form J L hu hv (Nat.succ_pos j) (qpos i)))

theorem square_uniform (H : SquareTrace.External) (N : Nonstationary)
    (hξ : 0 < ξ) (hx : ξ ≤ 1/20) (hg : 2*ξ < η) (ha : 0 < A) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → sign J.F J.D = 1 →
      ∀ r : ℕ, 0 < r → (J.D.q:ℝ)^2*r ≤ K J^(1-η) →
      ‖SquareTrace.moment J r - SquareTrace.main J r - square J r ξ‖ ≤ C * K J ^ (-A) := by
  obtain ⟨C,K₁,hC,h₁⟩ := Window.moment H hξ hx ha (show 0 < η by linarith)
  obtain ⟨D,K₂,hD,h₂⟩ := summed hξ hx hg ha N H.first.contour
  refine ⟨C+D,max K₁ K₂,by positivity,?_⟩
  intro J hk hs r hr hq
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _
    (Window.exterior J (fun u v => Window.square J u v ξ) r) _).trans
    (add_le_add (h₁ J (le_of_max_le_left hk) hs r hr hq)
      (h₂ J J (le_of_max_le_right hk) rfl (Exterior.period J) (Exterior.period J) r hq))

theorem mixed_uniform (H : MixedReduction.External) (N : Nonstationary)
    (hξ : 0 < ξ) (hx : ξ ≤ 1/20) (hg : 2*ξ < η) (ha : 0 < A) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ P : Pair, K₀ ≤ K (left P) → P.D₂.q < P.D₁.q →
      ∀ r : ℕ, 0 < r → (MixedTrace.Q P:ℝ)^2*r ≤ K (left P)^(1-η) →
      ‖(mixedError P r:ℂ) - MixedTrace.error P r - mixed P r ξ‖ ≤ C * K (left P) ^ (-A) := by
  obtain ⟨C,K₁,hC,h₁⟩ := Window.mixed_total H.poisson H.first.contour hξ hx ha
  obtain ⟨D,K₂,hD,h₂⟩ := summed hξ hx hg ha N H.first.contour
  refine ⟨C+D,max 6 (max K₁ K₂),by positivity,?_⟩
  intro P hk hs r hr hq
  obtain ⟨hk₀,hk'⟩ := max_le_iff.mp hk
  have hb := hq.trans ((Real.rpow_le_rpow_of_exponent_le (weight_gt (left P)).le
    (by linarith : 1-η ≤ 1)).trans_eq (Real.rpow_one _))
  rw [MixedTrace.exact_split P Dyadic.partition H.poisson H.first H.hecke hk₀ hs r hr,
    add_sub_cancel_right,add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _
    (Window.exterior (left P) (fun u v => Window.mixed P u v ξ) r) _).trans
    (add_le_add (h₁ P (le_of_max_le_left hk') r hb)
      (h₂ (left P) (Joint.second P) (le_of_max_le_right hk') rfl
        (MixedTrace.firstPeriod P) (MixedTrace.secondPeriod P) r hq))

end QuadraticTwists.Arithmetic.FiniteTrace


namespace QuadraticTwists.Arithmetic.FiniteTrace
open Real Sieve DoublePoisson Poisson Frequency

theorem scaled {M N c Q v : ℝ} (hm : 0 < M) (hn : 0 < N) (hc : 0 < c) (hq : 0 < Q)
    (hv : 0 ≤ v) :
    (8 * angular v M N c)^2 = step M c Q * step N c Q * (256 * Q^2 * v) := by
  unfold angular step
  rw [mul_pow,div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem product_range {J : Instance} {Q v j : ℕ} {b z : ℤ × ℤ} (hq : 0 < Q)
    (hz : z ∈ kept J Q v j b) :
    0 < z.1*z.2 ∧ z.1*z.2 < (256:ℤ)*(Q:ℤ)^2*v := by
  let M := Dyadic.scale b.1
  let N := Dyadic.scale b.2
  let c := ((j+1:ℕ):ℝ)
  let X := step M c Q
  let Y := step N c Q
  let W := 8*angular v M N c
  have hm : 0 < M := Dyadic.scale_pos _
  have hn : 0 < N := Dyadic.scale_pos _
  have hc : 0 < c := by unfold c; positivity
  have hp : 0 < X*Y := by unfold X Y step; positivity
  obtain ⟨hr,ht,_,_⟩ := survivor hz
  change max |X*z.1| |Y*z.2| < W at hr
  change 0 < X*z.1*(Y*z.2) at ht
  have he : X*z.1*(Y*z.2) = X*Y*((z.1:ℝ)*z.2) := by ring
  have hw : 0 < W := (abs_nonneg _).trans_lt ((le_max_left _ _).trans_lt hr)
  have hu : X*z.1*(Y*z.2) < W^2 := by
    rw [← abs_of_pos ht,abs_mul,sq]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
      ((le_max_left _ _).trans hr.le) ((le_max_right _ _).trans_lt hr) (abs_nonneg _) hw
  rw [he] at ht hu
  have hi : W^2 = X*Y*(256*(Q:ℝ)^2*v) := scaled hm hn hc (by positivity) (by positivity)
  rw [hi] at hu
  exact ⟨by exact_mod_cast pos_of_mul_pos_right ht hp.le,
    by exact_mod_cast lt_of_mul_lt_mul_left hu hp.le⟩

/-- Every contributing frequency is either a candidate or has product
in the indicated range above the threshold, including equality. -/
theorem dichotomy {J L : Instance} {D E : Primitive} {Q u v j : ℕ} {b z : ℤ × ℤ}
    (i : Period Q D) (e : Period Q E) (hz : z ∈ kept J Q v j b)
    (h : packet Dyadic.partition J L i e u v (j+1) b z ≠ 0) :
    (j+1,z) ∈ SaddleSum.candidates (Q^2*v) ∨
      ((Q^2*v:ℕ):ℤ) ≤ z.1*z.2 ∧ z.1*z.2 < (256:ℤ)*(Q:ℤ)^2*v := by
  obtain ⟨hp,hu⟩ := product_range (qpos i) hz
  by_cases ht : z.1*z.2 < ((Q^2*v:ℕ):ℤ)
  · left
    apply SaddleSum.forced_candidate i e (Nat.succ_pos _) _ hp ht
    rw [SaddleSum.coefficient_eq]
    rw [packet, if_neg (show z ≠ 0 by intro h'; simp [h'] at hp)] at h
    exact left_ne_zero_of_mul h
  exact Or.inr ⟨le_of_not_gt ht,hu⟩

end QuadraticTwists.Arithmetic.FiniteTrace
