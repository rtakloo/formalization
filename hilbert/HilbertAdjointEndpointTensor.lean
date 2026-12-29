import HilbertAdjointSelectedTensor
import HilbertMixedHaarExistence

/-!
# §29, TeX lines 6722–6759. Two selected tensors for the norm formula

Use the completed cuspidal law of Michel–Venkatesh (2.2)–(2.5),
Lemma 2.2.3 as an external input on just the two endpoint tensors.
The realizations may have different local tables, profiles on the deleted
places, and locations for the global scalar. Only the squared norms of
the two supplied coefficients need to match the actual shifted evaluations.
-/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset Multiplicative Real
open scoped Classical
attribute [local instance] localMeas localBorel localProper mixedUnitBorel mixedUnitCountable
  adelicMeas adelicBorel finiteGroupTop
  realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupHausdorff finiteGroupCompact finiteGroupCountable
  finitePGLHaar_isHaar diagonal_discrete diagonal_countable trace_product_right
  traceQuotientHausdorff traceQuotientOpens traceVolume_finite traceVolume_openPos
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "dF" => localExponent (differentIdeal ℤ (𝓞 F))
local notation "ψ" => mixedDomainChar (F:=F) mixedTraceChar
local notation "Γ" => MonoidHom.range (diagonalPGL F)
local notation "H" => TraceGroup F
local notation "WR" => V → RealPGL → ℂ

variable (S T : Finset (FinitePlace F))
    (L : ∀ w ∈ T, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (σ : ∀ w (hw : w ∈ T), (L w hw).D.Ω)
    (g : ∀ w : FinitePlace F, w ∉ S → AdjointGoodData w)
    [IsTotallyReal F] [Countable F]
    (ξ : Measure (AdeleRing (𝓞 F) F)) (s : Set (AdeleRing (𝓞 F) F))
    (φ : TraceQuotient F → ℂ) (n : InfinitePlace F → ℕ)
    (η₀ η₁ : Measure (TraceGroup F)) [η₀.IsHaarMeasure] [η₁.IsHaarMeasure]
    (κ : ℝ) (m : InfinitePlace F → Measure ℝˣ) [∀ v, (m v).IsHaarMeasure]
    (μ : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (μ w).IsHaarMeasure]

def adjointEndpointFactors (α : P → ℂˣ) (W : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R : WR) : Prop :=
  (∀ z : H, whittakerAxis ψ ξ s φ z =
    ttLineCoefficient T L ξ s φ * ((∏ᶠ w, W w (z.1 w)) * ∏ v, R v (z.2 v))) ∧
  (∀ v y hy, R v (mellinDiag y hy) = lowestWhittaker ((n v+1)/2) y) ∧
  (∀ w (hw : w ∈ T) y (hy : y ≠ 0), W w (shiftAt w y hy) =
    whittakerAt w (L w hw) (σ w hw) ((L w hw).h (σ w hw)) y) ∧
  (∀ w ∉ T, MixedSphericalTable w (W w) (α w))

/-- The completed law before changing either the global or local measures. -/
def adjointEndpointCompleted (v₀ : V) (J : ℂ) (a : P → ℂ) (W : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R : WR) : Prop :=
  (↑(∫ z in leftDomain Γ, ‖φ (leftProjection Γ z)‖^2 ∂η₁) : ℂ) =
    2 * adjointCompleteZeta F 2 * ↑(Real.sqrt (absDiscWW F)) / ↑κ *
    ((J * ∏ w ∈ S, a w) * adjointGammaFactor (fun v => n v + 1) 1) *
    (∏ v, (↑(∫ y : ℝˣ, ‖(if v = v₀ then ttLineCoefficient T L ξ s φ else 1) *
        R v (mellinDiag y.val y.ne_zero)‖^2 ∂m v) : ℂ) /
      ((Complex.Gammaℝ 1 / Complex.Gammaℝ 2) *
      (Complex.Gammaℝ (1+1) * Complex.Gammaℂ (1+↑(n v+1:ℕ)-1)))) *
    (∏' w, adjointSelectedRatio w (W w) (adjointSelectedValue S g a w) (μ w))

def adjointEndpointRealLaw (h : S ⊆ T) (J ρ : ℂ) : Prop :=
  1 = adjointMVConstant η₀ η₁ (adjointCompleteTwo F) κ * ‖ρ‖^2 *
    (J.re * (∏ v, adjointRealAtOne (n v))) *
    (∏ v, (∫ y : ℝˣ, ‖lowestWhittaker ((n v+1)/2) y.val‖^2 ∂mixedRealUnitsMeasure) /
      (π * adjointRealAtOne (n v))) *
    (∏' w, adjointFiniteRatio T mixedTraceChar dF (fun w => L w.val w.property)
      (fun w => σ w.val w.property) (adjointNormLocal S g (fun _ => 1))
      adjointZetaOne adjointZetaTwo (fun v hv => g v (fun x => hv (h x))) w).re

/-- The completed formula is independent of the realization and the location of
the scalar. This calculation keeps S fixed even when T strictly enlarges S. -/
theorem adjoint_endpoint_real_iff
    (h : S ⊆ T) (α : P → ℂˣ) (ha : ∀ w (hw : w ∉ T), (g w (fun x => hw (h x))).α = α w)
    (unit : (∫ z in leftDomain Γ, ‖φ (leftProjection Γ z)‖^2 ∂η₀) = 1)
    (hm : ∀ v, m v (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) = differentScale dF w)
    (ρ : ℂ) (matchρ : ‖ρ‖^2 = ‖ttLineCoefficient T L ξ s φ‖^2)
    (v₀ : V) (J : ℂ) (a : P → ℂ) (W : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R : WR)
    (fac : adjointEndpointFactors T L σ ξ s φ n α W R) :
    adjointEndpointCompleted S T L g ξ s φ n η₁ κ m μ v₀ J a W R ↔
    (∀ w ∈ S, a w ≠ 0) ∧ (J.re : ℂ) = J ∧
    adjointEndpointRealLaw S T L σ g n η₀ η₁ κ h J ρ := by
  obtain ⟨_,prof,sh,tab⟩ := fac
  have eq := adjoint_selected_place S T L σ g h W sh
    (fun w hw => by rw [ha w hw]; exact tab w hw) a μ (fun _ => 1)
  unfold adjointEndpointCompleted adjointEndpointRealLaw
  simp only [prof,eq,matchρ]
  let LT := fun w : T => L w.val w.property
  let σT := fun w : T => σ w.val w.property
  let B := adjointNormLocal S g (fun _ => 1)
  let gT := fun v (hv : v ∉ T) => g v (fun x => hv (h x))
  rw [← adjoint_mv_comparison η₀ η₁ (leftDomain Γ) (fun z => φ (leftProjection Γ z))
    unit (adjointCompleteTwo F) κ (J.re * (∏ v, adjointRealAtOne (n v))) v₀
    (ttLineCoefficient T L ξ s φ) n (fun _ => π) (fun v => adjointRealAtOne (n v))
    m hm T mixedTraceChar dF LT σT B gT μ (fun _ => 1) hμ]
  have hx : (∫ z in leftDomain Γ, ‖φ (leftProjection Γ z)‖^2 ∂η₁) ≠ 0 := by
    rw [adjoint_haar_domain η₀ η₁,unit,mul_one]
    exact_mod_cast (Measure.haarScalarFactor_pos_of_isHaarMeasure η₁ η₀).ne'
  have p := adjoint_mv_product T mixedTraceChar dF LT σT B gT μ (fun _ => 1) hμ
  rw [adjoint_complex_exceptional S a _ p.multipliable,
    (adjoint_complete_two F).2,adjoint_gamma_product_one,p.tprod_eq,
    (adjoint_finite_hasProd T mixedTraceChar dF LT σT B adjointZetaOne adjointZetaTwo gT).tprod_eq,
    Complex.re_ofReal_mul,Complex.ofReal_re,← prod_ne_zero_iff]
  simp only [adjoint_zeta_arch_ratio,adjoint_real_at_one]
  simp only [← Complex.ofReal_prod,
    ← Complex.ofReal_mul,← Complex.ofReal_div,show (2:ℂ) = ↑(2:ℝ) by norm_num]
  exact adjoint_complex_cancel hx _ _ _ _ _ _

omit [IsTotallyReal F] in
/-- The nonzero norm forces both the incomplete value and the coefficient
to be nonzero independently of any pole or Euler product argument. -/
theorem adjoint_endpoint_nonzero (h : S ⊆ T) (J ρ : ℂ)
    (eq : adjointEndpointRealLaw S T L σ g n η₀ η₁ κ h J ρ) :
    J.re ≠ 0 ∧ ρ ≠ 0 := by
  unfold adjointEndpointRealLaw at eq
  constructor
  · intro e
    simp [e] at eq
  · intro e
    simp [e] at eq

/-- First fix the good data and selected factors on S. Then take an arbitrary
second selection on T with the same unramified parameters off T. No local
tables, selected vectors or norm laws are required at intermediate sets.
The real constant is fixed before either adjoint value or coefficient. -/
theorem adjoint_selected_endpoints
    (N : ∀ w ∈ S, TracePlace w (mixedTraceChar w) (dF w))
    (c : ∀ w hw, (N w hw).D.Ω)
    (α : P → ℂˣ) (D : ℂ → ℂ)
    (base : TTSelectedWhittaker S N c α ξ s φ (fun v => (n v+1)/2) D)
    (unit : (∫ z in leftDomain Γ, ‖φ (leftProjection Γ z)‖^2 ∂η₀) = 1)
    (hk : 0 < κ)
    (hm : ∀ v, m v (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) = differentScale dF w) :
    0 < adjointMVConstant η₀ η₁ (adjointCompleteTwo F) κ ∧
    ∃ (G : ∀ w : P, w ∉ S → AdjointGoodData w)
      (W₀ : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R₀ : WR),
      (∀ w hw, (G w hw).α = α w) ∧
      adjointEndpointFactors S N c ξ s φ n α W₀ R₀ ∧
      ∀ (U : Finset P) (h : S ⊆ U)
        (M : ∀ w ∈ U, TracePlace w (mixedTraceChar w) (dF w))
        (b : ∀ w hw, (M w hw).D.Ω) (β : P → ℂˣ) (D' : ℂ → ℂ) (χ : TraceQuotient F → ℂ),
        (∀ w ∉ U, α w = β w) →
        TTSelectedWhittaker U M b β ξ s χ (fun v => (n v+1)/2) D' →
        (∫ z in leftDomain Γ, ‖χ (leftProjection Γ z)‖^2 ∂η₀) = 1 →
        ∃ (W₁ : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R₁ : WR),
          adjointEndpointFactors U M b ξ s χ n β W₁ R₁ ∧
          ∀ (v₀ v₁ : V) (J : ℂ) (a : P → ℂ) (ρ₀ ρ₁ : ℂ),
          ‖ρ₀‖^2 = ‖ttLineCoefficient S N ξ s φ‖^2 →
          ‖ρ₁‖^2 = ‖ttLineCoefficient U M ξ s χ‖^2 →
          (adjointEndpointCompleted S S N G ξ s φ n η₁ κ m μ v₀ J a W₀ R₀ ∧
           adjointEndpointCompleted S U M G ξ s χ n η₁ κ m μ v₁ J a W₁ R₁ ↔
           (∀ w ∈ S, a w ≠ 0) ∧ (J.re : ℂ) = J ∧ J.re ≠ 0 ∧ ρ₀ ≠ 0 ∧ ρ₁ ≠ 0 ∧
           adjointEndpointRealLaw S S N c G n η₀ η₁ κ (Subset.refl _) J ρ₀ ∧
           adjointEndpointRealLaw S U M b G n η₀ η₁ κ h J ρ₁) := by
  refine ⟨adjoint_mv_constant_pos η₀ η₁ (adjoint_complete_two F).1 hk,?_⟩
  choose ν hν mass using fun w : P => mixed_local_haar_exists w
  letI : ∀ w, (ν w).IsHaarMeasure := hν
  obtain ⟨G,hG⟩ := adjoint_selected_base S N c ξ s φ (fun v => (n v+1)/2) α D base ν mass
  obtain ⟨W₀,R₀,fac,prof,sh,tab,_⟩ := adjoint_selected_tensor S S N c G ξ s φ
    (fun v => (n v+1)/2) α D (Subset.refl _) hG base
  have f₀ : adjointEndpointFactors S N c ξ s φ n α W₀ R₀ :=
    ⟨fac,prof,sh,fun w hw => by rw [← hG w hw]; exact tab w hw⟩
  refine ⟨G,W₀,R₀,hG,f₀,?_⟩
  intro U h M b β D' χ agree sel unit'
  have hu (w : P) (hw : w ∉ U) : (G w (fun x => hw (h x))).α = β w :=
    (hG w _).trans (agree w hw)
  obtain ⟨W₁,R₁,fac',prof',sh',tab',_⟩ := adjoint_selected_tensor S U M b G ξ s χ
    (fun v => (n v+1)/2) β D' h hu sel
  have f₁ : adjointEndpointFactors U M b ξ s χ n β W₁ R₁ :=
    ⟨fac',prof',sh',fun w hw => by rw [← hu w hw]; exact tab' w hw⟩
  refine ⟨W₁,R₁,f₁,?_⟩
  intro v₀ v₁ J a ρ₀ ρ₁ e₀ e₁
  rw [adjoint_endpoint_real_iff S S N c G ξ s φ n η₀ η₁ κ m μ (Subset.refl _)
      α hG unit hm hμ ρ₀ e₀ v₀ J a W₀ R₀ f₀,
    adjoint_endpoint_real_iff S U M b G ξ s χ n η₀ η₁ κ m μ h
      β hu unit' hm hμ ρ₁ e₁ v₁ J a W₁ R₁ f₁]
  constructor
  · rintro ⟨⟨ha,hJ,r₀⟩,_,_,r₁⟩
    obtain ⟨neJ,ne₀⟩ := adjoint_endpoint_nonzero S S N c G n η₀ η₁ κ (Subset.refl _) J ρ₀ r₀
    exact ⟨ha,hJ,neJ,ne₀,(adjoint_endpoint_nonzero S U M b G n η₀ η₁ κ h J ρ₁ r₁).2,r₀,r₁⟩
  · rintro ⟨ha,hJ,_,_,_,r₀,r₁⟩
    exact ⟨⟨ha,hJ,r₀⟩,ha,hJ,r₁⟩

end QuadraticTwists.Hilbert.Hecke
