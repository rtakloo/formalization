import HilbertAdjointEdgeProduct
import HilbertHarmonicCapPatch

/-! §29, v1 lines 6760–6775. The two reduced real equations of
adjoint_selected_comparison determine the squared endpoint ratio.
They may come from separate local tests. No occurrence is needed
at an intermediate deletion set. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset MeasureTheory Filter Topology
open scoped Classical
attribute [local instance] localMeas localBorel localProper
variable {F ι : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

/-- One real norm equation in the convention of WW-F564, with
the general archimedean divisor of WW-F594 (constant π in WW-F564). -/
def adjointEndpointNorm (E : Finset P) (g : ∀ w : P, w ∉ E → AdjointGoodData w)
    (c : ℝ) (q : V → ℝ) (n : V → ℕ) (J : ℂ)
    (T : Finset P) (h : E ⊆ T) (τ : ∀ w : P, fieldAt w → ℂ) (d : P → ℕ)
    (L : ∀ w ∈ T, TracePlace w (τ w) (d w)) (σ : ∀ w hw, (L w hw).D.Ω) (r : ℂ) : Prop :=
  1 = c * ‖r‖^2 * (J.re * (∏ v, adjointRealAtOne (n v))) *
    (∏ v, (∫ y : ℝˣ, ‖lowestWhittaker ((n v+1)/2) y.val‖^2 ∂mixedRealUnitsMeasure) /
      (q v * adjointRealAtOne (n v))) *
    (∏' w, adjointFiniteRatio T τ d (fun w => L w.val w.property)
      (fun w => σ w.val w.property) (adjointNormLocal E g (fun _ => 1))
      adjointZetaOne adjointZetaTwo (fun v hv => g v (fun h' => hv (h h'))) w).re

section Comparison
variable {E U : Finset (FinitePlace F)} {g : ∀ w : FinitePlace F, w ∉ E → AdjointGoodData w}
    {c : ℝ} {q : InfinitePlace F → ℝ} {n : InfinitePlace F → ℕ} {J r : ℂ}
    {τ : ∀ w : FinitePlace F, fieldAt w → ℂ} {d : FinitePlace F → ℕ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (d w)} {σ : ∀ w hw, (L w hw).D.Ω}
    (base : adjointEndpointNorm E g c q n J E (Subset.refl _) τ d L σ r)
local notation "A" => adjointNormLocal E g (fun _ => 1)
local notation "D" => adjointNormFactor A
local notation "K" => c * (J.re * (∏ v, adjointRealAtOne (n v))) *
    (∏ v, (∫ y : ℝˣ, ‖lowestWhittaker ((n v+1)/2) (Units.val y)‖^2 ∂mixedRealUnitsMeasure) /
      (q v * adjointRealAtOne (n v)))

theorem adjoint_endpoint_finite (h : E ⊆ U)
    (B : ∀ w ∈ U, TracePlace w (τ w) (d w)) (b : ∀ w hw, (B w hw).D.Ω) (z : ℂ) :
    adjointEndpointNorm E g c q n J U h τ d B b z ↔ K * ‖z‖^2 = ∏ w ∈ U, D w := by
  have hp : (∏ w ∈ U, D w) ≠ 0 :=
    prod_ne_zero_iff.mpr fun w _ => (adjoint_edge_factor_pos E g w).ne'
  unfold adjointEndpointNorm
  rw [adjoint_norm_finite_inverse,prod_inv_distrib,← div_eq_mul_inv,eq_div_iff hp,one_mul,eq_comm]
  ring_nf

include base in
theorem adjoint_endpoint_iff (h : E ⊆ U)
    {ψ : ∀ w : P, fieldAt w → ℂ} {a : P → ℕ}
    (B : ∀ w ∈ U, TracePlace w (ψ w) (a w)) (b : ∀ w hw, (B w hw).D.Ω) (z : ℂ) :
    adjointEndpointNorm E g c q n J U h ψ a B b z ↔
      ‖adjointEdgeProduct E g r U‖^2 = ‖z‖^2 := by
  have hb := (adjoint_endpoint_finite _ L σ r).mp base
  have hk : K ≠ 0 := by
    have hp : (∏ w ∈ E, D w) ≠ 0 :=
      prod_ne_zero_iff.mpr fun w _ => (adjoint_edge_factor_pos E g w).ne'
    exact left_ne_zero_of_mul (hb.trans_ne hp)
  rw [adjoint_endpoint_finite,adjoint_edge_product_sq]
  conv_rhs => rw [← mul_right_inj' hk,← mul_assoc,hb,mul_comm,prod_sdiff h,eq_comm]

include base in
theorem adjoint_endpoint_base (hj : (J.re:ℂ) = J) :
    adjointJointBase E c q n (adjointEdgeProduct E g r) J := by
  refine ⟨1,(adjoint_complex_cancel (one_ne_zero : (1:ℝ) ≠ 0) _ _ _ _ J 1).mpr
    ⟨one_ne_zero,hj,?_⟩⟩
  unfold adjointEndpointNorm at base
  rw [adjoint_norm_finite_inverse] at base
  rw [adjoint_edge_product_base]
  apply base.trans
  congr 1
  refine prod_congr rfl fun w hw => ?_
  simp only [adjointNormFactor,adjointNormLocal,if_pos hw]

include base in
theorem adjoint_endpoint_joint (hj : (J.re:ℂ) = J)
    {ψ : ∀ w : P, fieldAt w → ℂ} {a : P → ℕ}
    (B : ∀ w ∈ U, TracePlace w (ψ w) (a w)) (b : ∀ w hw, (B w hw).D.Ω) :
    adjointJointBase E c q n (adjointEdgeProduct E g r) J ∧
      adjointJointEdges E U ψ a B b g (adjointEdgeProduct E g r) := by
  have hb := adjoint_endpoint_base base hj
  have hn := adjoint_edge_base_ne E hb
  rw [adjoint_edge_product_base] at hn
  exact ⟨hb,adjoint_edge_product_edges E g hn⟩

end Comparison

section Family
variable [IsTotallyReal F] [Countable F]
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos hHaar
  trace_product_right trace_product_haar adelicMeas adelicBorel fieldMeas addA axisAction axisConst
  axisMeas axisInv projMeas projBorel

variable (E : Finset (FinitePlace F))
    (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (ξ : Measure (AdeleRing (𝓞 F) F)) (s : Set (AdeleRing (𝓞 F) F))
    (N : ∀ w : FinitePlace F, TracePlace w (mixedTraceChar w)
      (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (x : ∀ w, ι → (N w).D.Ω) (H : ℕ → InfinitePlace F → ℕ)
    (α₀ : ℕ → ι → FinitePlace F → ℂˣ)
    (W : ℕ → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (block : ℕ → ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (D : ∀ w, MixedFamily w (N w)) (adm : ℕ → ι → Prop)
    (Y : ℕ → Finset ι) (g : ℕ → ι → ∀ w : FinitePlace F, w ∉ E → AdjointGoodData w)
    (c : ℝ) (q : InfinitePlace F → ℝ) (J r : ℕ → ι → ℂ)
local notation "occ" => harmonicCoefficientAt η ξ s N x H α₀ W block
local notation "dF" => fun w : FinitePlace F => localExponent (differentIdeal ℤ (𝓞 F)) w
local notation "wt" => fun (k : ℕ) (j : InfinitePlace F) => 2*H k j-1

/-- The base equation is needed throughout the carrier, including
exceptional indices. At a cutoff compare only one active occurrence.
The chosen system b precedes the cutoff and all its tests. -/
theorem adjoint_endpoint_active
    (base : ∀ᶠ k in atTop, ∀ i ∈ Y k,
      ((J k i).re : ℂ) = J k i ∧
      adjointEndpointNorm E (g k i) c q (wt k) (J k i) E (Subset.refl _)
        mixedTraceChar dF (fun w _ => N w) (fun w _ => x w i) (r k i))
    (enlarged : ∀ᶠ R in atTop, ∀ B : ∀ w ∈ adjointCutoff E R, SpectralTest (N w).D (N w).h,
      let U := adjointCutoff E R
      ∀ᶠ k in atTop, ∀ i ∈ Y k, adm k i → (∀ w ∉ U, ((D w).label (x w i)).1 = 0) →
        (∀ w : U, (B w.val w.property).A (x w i) ≠ 0) →
        (∃ z, occ k i U z) → ∃ z, occ k i U z ∧
          adjointEndpointNorm E (g k i) c q (wt k) (J k i) U subset_union_left
            mixedTraceChar dF (fun w _ => N w) (fun w _ => x w i) z) :
    let b := fun k i => adjointEdgeProduct E (g k i) (r k i)
    (∀ᶠ k in atTop, ∀ (U : Finset P) (τ : ∀ w : P, fieldAt w → ℂ) (d : P → ℕ)
      (L : ∀ w ∈ U, TracePlace w (τ w) (d w)) (σ : ι → ∀ w hw, (L w hw).D.Ω),
      ∀ i ∈ Y k, adjointJointBase E c q (wt k) (b k i) (J k i) ∧
        adjointJointEdges E U τ d L (σ i) (g k i) (b k i)) ∧
    (∀ᶠ R in atTop, ∀ B : ∀ w ∈ adjointCutoff E R, SpectralTest (N w).D (N w).h,
      let U := adjointCutoff E R
      ∀ᶠ k in atTop, ∀ i ∈ Y k, adm k i → (∀ w ∉ U, ((D w).label (x w i)).1 = 0) →
        (∀ w : U, (B w.val w.property).A (x w i) ≠ 0) →
        (∃ z, occ k i U z) → ∃ z, occ k i U z ∧ ‖b k i U‖^2 = ‖z‖^2) := by
  intro b
  constructor
  · filter_upwards [base] with k hk
    intro U τ d L σ i hi
    exact adjoint_endpoint_joint (hk i hi).2 (hk i hi).1 L (σ i)
  filter_upwards [enlarged] with R hR
  intro B U
  filter_upwards [base,hR B] with k hk h
  intro i hi ha hout act ex
  obtain ⟨z,hz,hn⟩ := h i hi ha hout act ex
  exact ⟨z,hz,(adjoint_endpoint_iff (hk i hi).2 (U:=U) subset_union_left
    (fun w _ => N w) (fun w _ => x w i) z).mp hn⟩

end Family
end QuadraticTwists.Hilbert.Hecke
