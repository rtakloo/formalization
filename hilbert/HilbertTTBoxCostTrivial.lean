import HilbertTTBoxTrilinearCost
import HilbertTTTrilinearRanges

/-! §27, v1 lines 6260–6273 and 6456–6459. The cost of a box in the
trivial range G ≤ K^τ. The lattice count for the trilinear sums and the
separated amplitudes give K^(−1/3+ε+τ)√T with no further input. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Real Finset NumberField Oscillation MeasureTheory
open scoped Classical ENNReal nonZeroDivisors
set_option maxHeartbeats 2000000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem tt_box_cost_trivial (I : FractionalIdeal (𝓞 F)⁰ F) (μ : Measure ℝˣ)
    [μ.IsHaarMeasure]
    (hm : μ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (m : ℕ) {C ε η : ℝ} (hc : 1 ≤ C) (he : 0 < ε) (hη : 0 < η) :
    ∃ L : ℝ, 0 < L ∧ ∀ (Z Ws : Finset F) (S : F → Prop) (h : InfinitePlace F → ℕ)
      (U W : InfinitePlace F → ℝ) (P H T τ : ℝ) (sz sw : InfinitePlace F → Bool)
      (u v c : F → ℂ),
      let p := (Z ×ˢ Ws).filter (fun x => S (x.1+x.2))
      let K := ∏ i, 2*(h i:ℝ)
      let D := ∏ i, max 1 (max (U i) (W i)/P)
      let ρ := ∏ i, min (U i) (W i)/max (U i) (W i)
      let A := (16*((2*H^2)^2*(2*H)^6*(32*π^2)^2))^Fintype.card (InfinitePlace F)
      p.Nonempty → (∀ i, 2 ≤ h i) → 0 < P → 1 ≤ H → 0 < T →
      (p.card:ℝ) ≤ C*K^m → (∀ i, 0 < U i) → (∀ i, 0 < W i) →
      (∀ x ∈ p, ∀ i, P/H ≤ arch IsTotallyReal.isReal (x.1+x.2) i ∧
        arch IsTotallyReal.isReal (x.1+x.2) i ≤ H*P) →
      (∀ x ∈ p, ∀ i, U i ≤ |arch IsTotallyReal.isReal x.1 i| ∧
        |arch IsTotallyReal.isReal x.1 i| < 2*U i) →
      (∀ x ∈ p, ∀ i, W i ≤ |arch IsTotallyReal.isReal x.2 i| ∧
        |arch IsTotallyReal.isReal x.2 i| < 2*W i) →
      (∀ x ∈ p, ∀ i, decide (0 < arch IsTotallyReal.isReal x.1 i) = sz i ∧
        decide (0 < arch IsTotallyReal.isReal x.2 i) = sw i) →
      (∀ x, ‖u x‖ ≤ 1) → (∀ y, ‖v y‖ ≤ 1) → (∀ s, ‖c s‖ ≤ 1) →
      η ≤ (∏ i, U i) → η ≤ (∏ i, W i) →
      (∀ z ∈ Z, z ∈ groupOf I ∧ ∀ i, |arch IsTotallyReal.isReal z i| ≤ 2*U i) →
      (∀ w ∈ Ws, w ∈ groupOf I ∧ ∀ i, |arch IsTotallyReal.isReal w i| ≤ 2*W i) →
      (∏ i, max (U i) (W i)) ≤ T*D →
      ttLengthGain K T ρ ≤ K^τ →
      ‖∑ x ∈ p, u x.1 * v x.2 * c (x.1+x.2) * ttRegularReal μ h (-x.1/x.2) / (T:ℂ)‖ ≤
        2^Fintype.card (InfinitePlace F)*L*A^((1:ℝ)/4) *
          (K^(-(1:ℝ)/3+ε+τ)*T^((1:ℝ)/2)) := by
  obtain ⟨L,hL,hcost⟩ := tt_box_trilinear_cost (F:=F) μ hm m hc he
  obtain ⟨bt,hbt,htriv⟩ := tt_trisum_lattice I hη
  refine ⟨L*bt,mul_pos hL (zero_lt_one.trans_le hbt),?_⟩
  intro Z Ws S h U W P H T τ sz sw u v c p K D ρ A hne hh hP hH hT hcard hu hw ha hz hy hs
    hu1 hv1 hc1 hU hW hZ hWs hM hG
  have h1 := hcost Z Ws S h U W P H T τ 1 1 bt sz sw u v c hne hh hP hH hT hcard hu hw ha
    hz hy hs hu1 hv1 hc1 le_rfl zero_le_one le_rfl (zero_le_one.trans hbt) hM
    (fun hlt => absurd hlt (not_lt.mpr hG))
    (fun b _ A₁ A₂ A₃ n1 n2 n3 _ _ => by
      rw [mul_one,mul_comm]
      exact htriv U W Z Ws A₁ A₂ A₃ _ hu hw hU hW hZ hWs n1 n2 n3)
  rw [mul_one] at h1
  exact h1

end QuadraticTwists.Hilbert.Hecke
