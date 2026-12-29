import HilbertAdjointEndpointNorm
import HilbertAdjointEndpointTensor
import HilbertWWSatakeTable

/-! §29, lines 6750–6775. Compare separately selected Whittaker
tensors by squared spherical traces. Fix the comparison data before
the enlargement. The completed identity at a single set is the
Michel–Venkatesh input of HilbertAdjointEndpointTensor. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset Real
open scoped Classical
attribute [local instance] localMeas localBorel localProper mixedUnitBorel mixedUnitCountable
  adelicMeas adelicBorel finiteGroupTop
  realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupHausdorff finiteGroupCompact finiteGroupCountable
  finitePGLHaar_isHaar diagonal_discrete diagonal_countable trace_product_right
  traceQuotientHausdorff traceQuotientOpens traceVolume_finite traceVolume_openPos
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "dF" => localExponent (differentIdeal ℤ (𝓞 F))
local notation "Γ" => MonoidHom.range (diagonalPGL F)
local notation "H" => TraceGroup F
local notation "WR" => V → RealPGL → ℂ

def adjointTraceSq (a : ℂˣ) := (2 * (a:ℂ).re)^2

theorem adjoint_trace_inverse (a : ℂˣ) (ha : ‖(a:ℂ)‖ = 1) :
    adjointTraceSq a⁻¹ = adjointTraceSq a ∧ adjointTraceSq (-a) = adjointTraceSq a := by
  have h : ((a⁻¹:ℂˣ):ℂ) = starRingEnd ℂ (a:ℂ) := by
    rw [Units.val_inv_eq_inv_val,Complex.inv_eq_conj ha]
  simp only [adjointTraceSq,h,Complex.conj_re,Units.val_neg,Complex.neg_re,mul_neg,neg_sq,
    and_self]

theorem adjoint_trace_polynomial (a : ℂˣ) (ha : ‖(a:ℂ)‖ = 1) (t : ℂ) :
    (1-(a:ℂ)^2*t)*(1-t)*(1-((a:ℂ)⁻¹)^2*t) =
    (1-t)*((1+t)^2-(adjointTraceSq a:ℂ)*t) := by
  have hn := a.ne_zero
  rw [adjointTraceSq,Complex.ofReal_pow,← ww_unitary_trace _ ha]
  field_simp
  ring

section Compare
variable {E T : Finset (FinitePlace F)}
    (g G : ∀ w : FinitePlace F, w ∉ E → AdjointGoodData w)
local notation "A" => adjointNormLocal E g (fun _ => 1)
local notation "B" => adjointNormLocal E G (fun _ => 1)

theorem adjoint_trace_local (w : P)
    (agree : ∀ hw, adjointTraceSq (g w hw).α = adjointTraceSq (G w hw).α) :
    A w = B w := by
  by_cases hw : w ∈ E
  · simp [adjointNormLocal,hw]
  apply Complex.ofReal_injective
  rw [adjoint_norm_local_value E g _ w hw,adjoint_norm_local_value E G _ w hw,
    adjoint_trace_polynomial _ (g w hw).ha,adjoint_trace_polynomial _ (G w hw).ha,agree hw]

theorem adjoint_trace_endpoint (h : E ⊆ T)
    (agree : ∀ w ∈ T, ∀ hw, adjointTraceSq (g w hw).α = adjointTraceSq (G w hw).α)
    {τ : ∀ w : P, fieldAt w → ℂ} {d : P → ℕ}
    (L : ∀ w ∈ T, TracePlace w (τ w) (d w)) (σ : ∀ w hw, (L w hw).D.Ω)
    (c : ℝ) (q : V → ℝ) (n : V → ℕ) (J r : ℂ) :
    adjointEndpointNorm E g c q n J T h τ d L σ r ↔
      adjointEndpointNorm E G c q n J T h τ d L σ r := by
  have he : (∏ w ∈ T, adjointNormFactor A w) = ∏ w ∈ T, adjointNormFactor B w := by
    refine prod_congr rfl fun w hw => ?_
    rw [adjointNormFactor,adjointNormFactor,adjoint_trace_local g G w (agree w hw)]
  rw [adjoint_endpoint_finite,adjoint_endpoint_finite,he]

variable [IsTotallyReal F] [Countable F]
    (L : ∀ w ∈ T, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (σ : ∀ w (hw : w ∈ T), (L w hw).D.Ω)
    (ξ : Measure (AdeleRing (𝓞 F) F)) (s : Set (AdeleRing (𝓞 F) F))
    (φ : TraceQuotient F → ℂ) (n : InfinitePlace F → ℕ)
    (η₀ η₁ : Measure (TraceGroup F)) [η₀.IsHaarMeasure] [η₁.IsHaarMeasure]
    (κ : ℝ) (m : InfinitePlace F → Measure ℝˣ) [∀ v, (m v).IsHaarMeasure]
    (μ : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (μ w).IsHaarMeasure]
local notation "C" => adjointMVConstant η₀ η₁ (adjointCompleteTwo F) κ

omit [η₁.IsHaarMeasure] [∀ v, (m v).IsHaarMeasure] [∀ w, (μ w).IsHaarMeasure] in
theorem adjoint_trace_completed
    (agree : ∀ w hw, adjointTraceSq (g w hw).α = adjointTraceSq (G w hw).α)
    (v : V) (J : ℂ) (a : P → ℂ) (W : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R : WR) :
    adjointEndpointCompleted E T L g ξ s φ n η₁ κ m μ v J a W R ↔
      adjointEndpointCompleted E T L G ξ s φ n η₁ κ m μ v J a W R := by
  have he : adjointSelectedValue E g a = adjointSelectedValue E G a := by
    funext w
    simp only [adjointSelectedValue,adjoint_trace_local g G w (agree w)]
  unfold adjointEndpointCompleted
  rw [he]

/-- Use the selected tables off T. The good data G of the completed
law need only give their squared traces there. On T outside E only
the fixed comparison system g matters for the real norm. -/
theorem adjoint_trace_selection (h : E ⊆ T) (α : P → ℂˣ) (D : ℂ → ℂ)
    (data : TTSelectedWhittaker T L σ α ξ s φ (fun v => (n v+1)/2) D)
    (unit : (∫ z in leftDomain Γ, ‖φ (leftProjection Γ z)‖^2 ∂η₀) = 1)
    (hm : ∀ v, m v (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) = differentScale dF w) :
    ∃ (W : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R : WR),
      adjointEndpointFactors T L σ ξ s φ n α W R ∧
      ∀ G : ∀ w : P, w ∉ E → AdjointGoodData w,
      (∀ w hw, w ∉ T → adjointTraceSq (G w hw).α = adjointTraceSq (α w)) →
      (∀ w ∈ T, ∀ hw, adjointTraceSq (G w hw).α = adjointTraceSq (g w hw).α) →
      ∀ (z : ℂ), ‖z‖^2 = ‖ttLineCoefficient T L ξ s φ‖^2 →
      ∀ (v : V) (J : ℂ) (a : P → ℂ),
      adjointEndpointCompleted E T L G ξ s φ n η₁ κ m μ v J a W R ↔
      (∀ w ∈ E, a w ≠ 0) ∧ (J.re : ℂ) = J ∧
        adjointEndpointNorm E g C (fun _ => π) n J T h mixedTraceChar dF L σ z := by
  choose ν hν mass using fun w : P => mixed_local_haar_exists w
  letI : ∀ w, (ν w).IsHaarMeasure := hν
  obtain ⟨u,hu⟩ := adjoint_selected_base T L σ ξ s φ (fun j => (n j+1)/2) α D data ν mass
  obtain ⟨W,R,fac,prof,sh,tab,_⟩ := adjoint_selected_tensor T T L σ u ξ s φ
    (fun j => (n j+1)/2) α D (Subset.refl _) hu data
  have hf : adjointEndpointFactors T L σ ξ s φ n α W R :=
    ⟨fac,prof,sh,fun w hw => by rw [← hu w hw]; exact tab w hw⟩
  refine ⟨W,R,hf,?_⟩
  intro G away added z hz v J a
  let aux := fun (w : P) (hw : w ∉ E) => if ht : w ∉ T then u w ht else G w hw
  have ha (w) (hw : w ∉ T) : (aux w (fun x => hw (h x))).α = α w := by
    simp only [aux,dif_pos hw,hu]
  have hb (w hw) : adjointTraceSq (G w hw).α = adjointTraceSq (aux w hw).α := by
    by_cases ht : w ∉ T
    · rw [away w hw ht,ha w ht]
    simp only [aux,dif_neg ht]
  have hc (w) (ht : w ∈ T) (hw) :
      adjointTraceSq (aux w hw).α = adjointTraceSq (g w hw).α :=
    (hb w hw).symm.trans (added w ht hw)
  rw [adjoint_trace_completed G aux L ξ s φ n η₁ κ m μ hb v J a W R,
    adjoint_endpoint_real_iff E T L σ aux ξ s φ n η₀ η₁ κ m μ h α ha unit hm hμ z hz v J a W R hf,
    ← adjoint_trace_endpoint aux g h hc L σ C (fun _ => π) n J z]
  rfl

/-- The base system and norm are chosen before even specifying
the enlargement. An endpoint law may use its own scalar location,
exceptional factors and representative of each reciprocal pair. -/
theorem adjoint_trace_start (α : P → ℂˣ) (D : ℂ → ℂ)
    (data : TTSelectedWhittaker T L σ α ξ s φ (fun v => (n v+1)/2) D)
    (unit : (∫ z in leftDomain Γ, ‖φ (leftProjection Γ z)‖^2 ∂η₀) = 1)
    (hm : ∀ v, m v (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) = differentScale dF w) :
    ∃ (u : ∀ w : P, w ∉ T → AdjointGoodData w)
      (W : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R : WR),
    (∀ w hw, (u w hw).α = α w) ∧ adjointEndpointFactors T L σ ξ s φ n α W R ∧
    ∀ (r : ℂ), ‖r‖^2 = ‖ttLineCoefficient T L ξ s φ‖^2 →
    ∀ (v : V) (J : ℂ) (a : P → ℂ),
    adjointEndpointCompleted T T L u ξ s φ n η₁ κ m μ v J a W R →
    (J.re:ℂ) = J ∧
    adjointEndpointNorm T u C (fun _ => π) n J T (Subset.refl _) mixedTraceChar dF L σ r ∧
    ∀ (U : Finset P) (_h : T ⊆ U)
      (N : ∀ w ∈ U, TracePlace w (mixedTraceChar w) (dF w))
      (b : ∀ w hw, (N w hw).D.Ω)
      (β : P → ℂˣ) (D' : ℂ → ℂ) (χ : TraceQuotient F → ℂ),
      TTSelectedWhittaker U N b β ξ s χ (fun j => (n j+1)/2) D' →
      (∫ z in leftDomain Γ, ‖χ (leftProjection Γ z)‖^2 ∂η₀) = 1 →
      ∃ (W' : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R' : WR),
      adjointEndpointFactors U N b ξ s χ n β W' R' ∧
      ∀ G : ∀ w : P, w ∉ T → AdjointGoodData w,
      (∀ w hw, w ∉ U → adjointTraceSq (G w hw).α = adjointTraceSq (β w)) →
      (∀ w ∈ U, ∀ hw, adjointTraceSq (G w hw).α = adjointTraceSq (α w)) →
      ∀ z : ℂ, ‖z‖^2 = ‖ttLineCoefficient U N ξ s χ‖^2 →
      ∀ (v' : V) (a' : P → ℂ),
      adjointEndpointCompleted T U N G ξ s χ n η₁ κ m μ v' J a' W' R' ↔
        (∀ w ∈ T, a' w ≠ 0) ∧ ‖adjointEdgeProduct T u r U‖^2 = ‖z‖^2 := by
  choose ν hν mass using fun w : P => mixed_local_haar_exists w
  letI : ∀ w, (ν w).IsHaarMeasure := hν
  obtain ⟨u,hu⟩ := adjoint_selected_base T L σ ξ s φ (fun j => (n j+1)/2) α D data ν mass
  obtain ⟨W,R,hf,calc₀⟩ := adjoint_trace_selection u L σ ξ s φ n η₀ η₁ κ m μ
    (Subset.refl _) α D data unit hm hμ
  refine ⟨u,W,R,hu,hf,?_⟩
  intro r hr v J a law
  obtain ⟨_,hj,hb⟩ := (calc₀ u (fun w hw _ => by rw [hu w hw])
    (fun _ _ _ => rfl) r hr v J a).mp law
  refine ⟨hj,hb,?_⟩
  intro U h N b β D' χ sel hu'
  obtain ⟨W',R',hf',calc₁⟩ := adjoint_trace_selection u N b ξ s χ n η₀ η₁ κ m μ
    h β D' sel hu' hm hμ
  refine ⟨W',R',hf',?_⟩
  intro G away added z hz v' a'
  have matchT (w) (hw : w ∈ U) (he : w ∉ T) :
      adjointTraceSq (G w he).α = adjointTraceSq (u w he).α := by
    rw [hu w he]
    exact added w hw he
  rw [calc₁ G away matchT z hz v' J a',adjoint_endpoint_iff hb h N b z,and_iff_right hj]

end Compare
end QuadraticTwists.Hilbert.Hecke
