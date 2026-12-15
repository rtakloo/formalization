import QuadraticTwists.TraceBounds

/-! # Theorem 20.3. Uniform mixed trace for a moving common period

Keep the period explicit in the bounds behind (2.4). The inequalities
on its second and fifth powers pay for the stationary phase range
and the absolute residue cost respectively. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve.SmallProduct
open Real Filter Topology Finset TraceError Aggregate MixedTrace Lattice Scaled Poisson

private theorem absorb {k q R A B D W ξ : ℝ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hW : 0 ≤ W)
    (hξ : 0 < ξ) (hcost : q^5 ≤ k^(ξ/2)) :
    (A*q*D+B*q*Z) * k^(-(1/3:ℝ)+ξ) * q^(2/3:ℝ) * √R +
      W * k^(-(1/3:ℝ)+ξ) * q^(2/3:ℝ) * √R ≤
      (A*D+B*Z+W) * k^(-(1/3:ℝ)+(ξ+ξ)) * √R := by
  have hz := Z_nonneg
  have hq' := zero_lt_one.trans_le hq
  have hk' := zero_lt_one.trans_le hk
  have hp : q^(2/3:ℝ) ≤ q :=
    (Real.rpow_le_rpow_of_exponent_le hq (by norm_num : (2/3:ℝ) ≤ 1)).trans_eq (Real.rpow_one q)
  have hh : q*q ≤ k^ξ := by
    rw [← sq]
    exact (pow_le_pow_right₀ hq (by decide : 2 ≤ 5)).trans
      (hcost.trans (Real.rpow_le_rpow_of_exponent_le hk (by linarith)))
  have hw : W ≤ W*q := le_mul_of_one_le_right hW hq
  calc
    _ = (A*q*D+B*q*Z+W) * q^(2/3:ℝ) * k^(-(1/3:ℝ)+ξ) * √R := by ring
    _ ≤ (A*q*D+B*q*Z+W*q) * q * k^(-(1/3:ℝ)+ξ) * √R := by gcongr
    _ = (A*D+B*Z+W) * (q*q) * k^(-(1/3:ℝ)+ξ) * √R := by ring
    _ ≤ (A*D+B*Z+W) * k^ξ * k^(-(1/3:ℝ)+ξ) * √R := by gcongr
    _ = _ := by rw [mul_assoc _ (k^ξ),← Real.rpow_add hk']; ring_nf

private theorem ordered {ε : ℝ} (he : 0 < ε) (E : MixedReduction.External)
    (Fou : QuadraticTwists.Active.Fourier) :
    ∃ W K₀ : ℝ, 0 ≤ W ∧ ∀ P : Pair, P.D₂.q < P.D₁.q → K₀ ≤ K (left P) →
      TraceError.period P^2 ≤ K (left P)^(1/12:ℝ) →
      TraceError.period P^5 ≤ K (left P)^(ε/4) →
      ∀ R : ℝ, 1 ≤ R → TraceError.period P^(4/3:ℝ)*R ≤ K (left P)^(2/3:ℝ) →
      weighted R (mixedError P) ≤ W * K (left P)^(-(1/3:ℝ)+ε) * √R := by
  let ξ := ε/2
  have hξ : 0 < ξ := by unfold ξ; positivity
  obtain ⟨A,hA,ha⟩ := MixedDiagonal.pointwise E.first.contour
  obtain ⟨D,hD,hdv⟩ := Cost.divisorBound ξ hξ
  obtain ⟨F,H,K₁,hF,hH,hf⟩ := StationaryPhase.expansion (by norm_num : (0:ℝ)<1/4)
    ⟨E.first.contour,E.poisson,Fou⟩
  obtain ⟨B,hB,hb⟩ := SaddleSum.entry_bound Cost.divisorBound hξ hF hH
  obtain ⟨C,hc,cf⟩ := firstDerivative
  obtain ⟨W,K₂,hW,hw⟩ := main_bound hc (show (0:ℝ) ≤ 1 by norm_num) hξ
    differencing cf E.first.contour Cost.divisorBound
  have hz := Z_nonneg
  refine ⟨A*D+B*Z+W,max (max 8 K₁) K₂,by positivity,?_⟩
  intro P ho hj hq2 hq5 R hr hrange
  obtain ⟨hk₁,h₂⟩ := max_le_iff.mp hj
  obtain ⟨hk,h₁⟩ := max_le_iff.mp hk₁
  have hkj : 0 < K (left P) := by linarith
  let q := TraceError.period P
  have hq : 0 < q := zero_lt_one.trans_le (period_ge P)
  have ht : R ≤ q^(-(4/3:ℝ)) * K (left P)^(2/3:ℝ) := by
    rw [Real.rpow_neg hq.le,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm]
    exact hrange
  obtain ⟨hl,hs'⟩ := MixedReduction.lengths P R ht hq2
  have hr' : 0 ≤ R := by linarith
  have hz' := hs'.trans ((Real.rpow_le_rpow_of_exponent_le (weight_gt (left P)).le
    (by norm_num : (3/4:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  rw [show ε/4 = ξ/2 by unfold ξ; ring] at hq5
  have hlead := hw (left P) (Joint.second P) rfl h₂ (firstPeriod P) (secondPeriod P)
    R hr hrange hz' (q ^ 5) (by positivity) (by rw [one_mul]; exact hq5) (mixed_factors _ _)
  have hsum := absorb (R:=R) (weight_gt (left P)).le (period_ge P)
    hA.le hB.le hD.le hW hξ hq5
  rw [show ξ+ξ = ε by unfold ξ; ring] at hsum
  refine (DualFinal.sum_bound (weight_gt (left P)).le (period_ge P) hr hrange
    (by positivity : 0 ≤ A*q*D) (by positivity : 0 ≤ B*q)
    (MixedReduction.split_dual P E (by linarith) ho hr') ?_ ?_ hlead).trans hsum
  · intro r hri
    have hrp : 0 < r := (mem_Icc.mp hri).1
    have hij := ha P hk _ (zero_le_one.trans (period_ge P)) (MixedCharacter.prefix_bound P) r hrp
    change |MixedTrace.error P r / √(r:ℝ)| ≤ _
    rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    apply hij.trans
    apply div_le_div_of_nonneg_right _ hkj.le
    rw [mul_assoc (A*q)]
    exact mul_le_mul_of_nonneg_left ((hdv r hrp).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) ((le_index hri hr').trans hl) hξ.le) hD.le))
      (by positivity)
  · intro u hu v hv
    have hu' : 0 < u := (mem_Icc.mp hu).1
    have hv' : 0 < v := (mem_Icc.mp hv).1
    obtain ⟨hZ,hZ'⟩ := MixedReduction.frame P hr hs' hu hv
    have hphase : ‖Hyperbola.phase (left P)‖ = 1 := by simp [Hyperbola.phase]
    rw [show (3/4:ℝ) = 1-1/4 by norm_num] at hZ'
    obtain ⟨I,hI⟩ := hf (left P) (Joint.second P) h₁ rfl (firstPeriod P) (secondPeriod P)
      u v hu' hv' (StationaryPhase.insertion (η:=1/4) (left P) (Q P) u v hu' hZ')
    have ht' := hb _ (show 2 ≤ K (left P) by linarith) (Q P) u v hu' hv' hZ
      (firstPeriod P) (secondPeriod P) (left P) (Joint.second P) I (MixedReduction.raw P u v)
      (P.D₁.value u) (Hyperbola.phase (left P)) (P.D₁.χ.norm_le_one _) hphase hI
    apply ht'.trans
    have hval := MixedReduction.amp_le P
    change _ ≤ B * TraceError.period P * K (left P)^ξ * K (left P) ^ (-(3/2:ℝ)) *
      (Q P:ℝ)^2 * (√(v:ℝ)/u)
    gcongr

/-- All constants here are uniform over pairs in either order. -/
theorem uniform_trace {ε : ℝ} (he : 0 < ε) (E : MixedReduction.External)
    (Fou : QuadraticTwists.Active.Fourier) :
    ∃ W K₀ : ℝ, 0 ≤ W ∧ ∀ P : Pair, K₀ ≤ K (left P) →
      TraceError.period P^2 ≤ K (left P)^(1/12:ℝ) →
      TraceError.period P^5 ≤ K (left P)^(ε/4) →
      ∀ R : ℝ, 1 ≤ R → TraceError.period P^(4/3:ℝ)*R ≤ K (left P)^(2/3:ℝ) →
      weighted R (mixedError P) ≤ W * K (left P)^(-(1/3:ℝ)+ε) * √R := by
  obtain ⟨W,K₀,hW,hw⟩ := ordered he E Fou
  refine ⟨W,K₀,hW,?_⟩
  intro P hk h2 h5 R hr hrange
  rcases lt_or_gt_of_ne (unequal P classification) with hlt|hlt
  · have h := hw (swap P) hlt hk (by rwa [swap_period]) (by rwa [swap_period])
      R hr (by rwa [swap_period])
    rw [funext (swap_error P)] at h
    exact h
  exact hw P hlt hk h2 h5 R hr hrange

end QuadraticTwists.Arithmetic.Sieve.SmallProduct
