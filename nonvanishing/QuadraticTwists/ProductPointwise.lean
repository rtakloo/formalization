import QuadraticTwists.ProductRegroup

/-! # The remaining local estimate for the product-conductor trace -/
noncomputable section
namespace QuadraticTwists.Arithmetic.ProductTail
open Sieve TraceError Finset Real DoublePoisson SaddleSum

/-- A paper-specific obligation. The integral sum is defined by the explicit
grid and the two Fourier spacings, with no spectral average in the premise. -/
def IntegralBound (η ξ ε : ℝ) : Prop :=
  ∃ B k₀ : ℝ, 0 < B ∧ ∀ P : Pair, k₀ ≤ K (left P) → P.D₂.q < P.D₁.q →
    ∀ u v : ℕ, 0 < u → 0 < v → (P.D₁.q:ℝ)*P.D₂.q*v ≤ K (left P)^(1-η) →
      ∀ t ∈ candidates (P.D₁.q*P.D₂.q*v),
        ‖totalIntegral P u v ξ t‖ ≤
          t.1 * √((P.D₁.q:ℝ)*P.D₂.q) * (B*K (left P)^(-1/2+ε)) / factor (P.D₁.q*P.D₂.q*v) t

theorem pointwise (A : Formula) (H : FirstMoment.External) (hh : SecondStart.Hecke)
    (hd : Cost.DivisorBound) {η ξ ε : ℝ} (he : 0 < ε) (hξ : 0 < ξ)
    (hs : ξ ≤ 1/20) (hg : 2*ξ < η) (hlocal : IntegralBound η ξ (ε/3)) :
    ∃ C k₀ : ℝ, 0 < C ∧ ∀ P : Pair, k₀ ≤ K (left P) → P.D₂.q < P.D₁.q →
      ∀ r : ℕ, 0 < r → (P.D₁.q:ℝ)*P.D₂.q*r ≤ K (left P)^(1-η) →
        |mixedError P r| ≤ C*K (left P)^(-1/2+ε)*√((P.D₁.q:ℝ)*P.D₂.q*r) := by
  obtain ⟨B,k₁,hB,h₁⟩ := hlocal
  obtain ⟨D,k₂,hD,h₂⟩ := approximate A H.contour (by norm_num : (0:ℝ) < 1) hξ hs hg
  obtain ⟨C,hC,h⟩ := MixedTrace.from_retained Dyadic.partition A H hh hd he (add_pos hB hD)
  refine ⟨C,max 8 (max k₁ k₂),hC,?_⟩
  intro P hk hlt r hr hq
  simp only [max_le_iff] at hk
  have hw := (weight_gt (left P)).le
  have hw' := one_pos.trans_le hw
  apply h P hk.1 hlt r hr (hq.trans (by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hw (show 1-η ≤ 1 by linarith)))
  intro u hu
  obtain ⟨hu',hv⟩ := MixedTrace.indices hu
  have hv' := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.div_le_self r u))
    (by positivity : 0 ≤ (P.D₁.q:ℝ)*P.D₂.q)).trans hq
  refine ⟨totalIntegral P u (r/u) ξ,?_,?_⟩
  · intro t ht
    refine (h₁ P hk.2.1 hlt u (r/u) hu' hv hv' t ht).trans ?_
    apply div_le_div_of_nonneg_right _ (by unfold SaddleSum.factor; positivity)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hD.le) (by positivity)) (by positivity)
  · refine (h₂ P hk.2.2 hlt u (r/u) hu' hv hv').trans ?_
    exact mul_le_mul (le_add_of_nonneg_left hB.le)
      (rpow_le_rpow_of_exponent_le hw (by linarith)) (by positivity) (by positivity)

end QuadraticTwists.Arithmetic.ProductTail
