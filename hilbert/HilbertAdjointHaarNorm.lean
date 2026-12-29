import HilbertAdjointNormEnlargement
import HilbertDiagonalMass
import HilbertDifferentDiscriminant
import HilbertMixedUnitTransport
import HilbertRealUnitWindowMass

/-! §29, v1 lines 6731–6738. Haar comparison in the Whittaker norm.
Use Michel–Venkatesh, The subconvexity problem for GL2 (arXiv:0903.3591),
§3.1.5 and §§4.1.2–3 for the product measures and character, (2.2),
(2.3), (2.5) and Lemma 2.2.3 for the cuspidal canonical norm.
The calculations below compare the right side on a pure tensor and the
left side on a common fundamental domain separately. The identification
by the global Rankin–Selberg theorem remains external. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset
open scoped Classical ENNReal
attribute [local instance] localMeas localBorel localProper mixedUnitBorel mixedUnitCountable
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "dF" => localExponent (differentIdeal ℤ (𝓞 F))
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

/-- A Haar measure on the punctured local field is determined by its
unit mass. Translate before comparing, to allow any different shift. -/
theorem adjoint_haar_transport (w : P)
    (ν μ : Measure (fieldAt w)ˣ) [ν.IsHaarMeasure] [μ.IsHaarMeasure]
    (hν : ν (Units.val ⁻¹' unitShell w) = 1)
    (hμ : μ (Units.val ⁻¹' unitShell w) = differentScale dF w)
    (W : (fieldAt w)ˣ → ℂ) (δ : (fieldAt w)ˣ) :
    (∫ y, ‖W (δ⁻¹ * y)‖^2 ∂μ) =
      (differentScale dF w).toReal * ∫ y, ‖W y‖^2 ∂ν := by
  letI : LocallyCompactSpace (fieldAt w)ˣ :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := fieldAt w)).locallyCompactSpace
  have e := Measure.isMulLeftInvariant_eq_smul μ ν
  have hc : (Measure.haarScalarFactor μ ν : ℝ≥0∞) = differentScale dF w := by
    rw [e, Measure.smul_apply, hν] at hμ
    change (Measure.haarScalarFactor μ ν : ℝ≥0∞) * 1 = differentScale dF w at hμ
    simpa using hμ
  have hh : μ = differentScale dF w • ν := by
    rw [← hc]
    exact e
  rw [integral_mul_left_eq_self (μ := μ) (fun x => ‖W x‖^2) δ⁻¹, hh,
    integral_smul_measure, smul_eq_mul]

/-- The exceptional model lives on the field. Evaluate the translated
shell directly on units, without any convention for an atom at zero. -/
theorem adjoint_haar_shell (w : P) {τ : fieldAt w → ℂ} {d : ℕ}
    (L : TracePlace w τ d) (σ : L.D.Ω)
    (μ : Measure (fieldAt w)ˣ) [μ.IsHaarMeasure]
    (hμ : μ (Units.val ⁻¹' unitShell w) = differentScale dF w) :
    (∫ y, ‖whittakerAt w L σ (L.h σ) y.val‖^2 ∂μ) =
      (differentScale dF w).toReal * ∫ y, ‖whittakerAt w L σ (L.h σ) y‖^2 ∂L.P.ν := by
  let δ := Units.mk0 L.Δ (delta_ne w (placeModel w L))
  let U : Set (fieldAt w)ˣ := Units.val ⁻¹' unitShell w
  have hf : (fun y : (fieldAt w)ˣ => ‖whittakerAt w L σ (L.h σ) y.val‖^2) =
      fun y => U.indicator (fun _ => (1:ℝ)) (δ⁻¹ * y) := by
    funext y
    rw [whittakerAt,L.H.vector,unitIndicator]
    have h : δ⁻¹ * y ∈ U ↔ L.Δ⁻¹ * y.val ∈ unitShell w := by
      simp [U,δ]
    by_cases hy : L.Δ⁻¹ * y.val ∈ unitShell w
    · rw [Set.indicator_of_mem hy,Set.indicator_of_mem (h.mpr hy),norm_one,one_pow]
    rw [Set.indicator_of_not_mem hy,Set.indicator_of_not_mem (mt h.mp hy),norm_zero]
    norm_num
  have hu : MeasurableSet U := (mixed_unit_embedding _).measurable (shell_meas w)
  rw [hf, integral_mul_left_eq_self (μ := μ) _ δ⁻¹, integral_indicator hu, setIntegral_const,
    Measure.real, show μ U = _ from hμ, smul_eq_mul, (adjoint_unit_norm w L σ).2]

section Finite
variable (S : Finset (FinitePlace F)) (τ : ∀ w : (FinitePlace F), fieldAt w → ℂ) (d : (FinitePlace F) → ℕ)
    (L : ∀ w : S, TracePlace w.val (τ w.val) (d w.val))
    (σ : ∀ w : S, (L w).D.Ω) (A : (FinitePlace F) → ℝ)
    (g : ∀ w : (FinitePlace F), w ∉ S → AdjointGoodData w)
    (μ : ∀ w : (FinitePlace F), Measure (fieldAt w)ˣ) [∀ w, (μ w).IsHaarMeasure]
    (δ : ∀ w : (FinitePlace F), (fieldAt w)ˣ)

/-- Local regularized squared norms in the multiplicative measures of
§3.1.5. The scalar is placed at a real place below. -/
def adjointMVFinite (w : P) : ℂ :=
  if hw : w ∈ S then
    ↑((∫ y, ‖whittakerAt w (L ⟨w,hw⟩) (σ ⟨w,hw⟩)
      ((L ⟨w,hw⟩).h (σ ⟨w,hw⟩)) y.val‖^2 ∂μ w) /
        (adjointZetaOne w * A w / adjointZetaTwo w))
  else
    let G := g w hw
    let r := (↑(Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) : ℂ)⁻¹
    let α := (G.α:ℂ)
    let D := (1-α^2*r)*(1-r)*(1-(α⁻¹)^2*r)
    (↑(∫ y, ‖adjointNewvector w G.T G.u ((δ w)⁻¹*y)‖^2 ∂μ w) : ℂ) /
      ((1-r)⁻¹ * D⁻¹ / (1-r^2)⁻¹)

theorem adjoint_mv_place
    (hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) = differentScale dF w) (w : P) :
    adjointMVFinite S τ d L σ A g μ δ w =
      ((differentScale dF w).toReal : ℂ) *
        adjointFiniteRatio S τ d L σ A adjointZetaOne adjointZetaTwo g w := by
  unfold adjointMVFinite adjointFiniteRatio
  by_cases hw : w ∈ S
  · rw [dif_pos hw,dif_pos hw,adjoint_haar_shell w _ _ (μ w) (hμ w),mul_div_assoc,Complex.ofReal_mul]
  rw [dif_neg hw,dif_neg hw,adjointGoodRatio]
  dsimp only
  rw [adjoint_haar_transport w (g w hw).ν (μ w) (g w hw).mass (hμ w)
    (adjointNewvector w (g w hw).T (g w hw).u) (δ w),Complex.ofReal_mul,mul_div_assoc]

theorem adjoint_mv_product
    (hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) = differentScale dF w) :
    HasProd (adjointMVFinite S τ d L σ A g μ δ)
      (((Real.sqrt (absDiscWW F))⁻¹ : ℝ) *
        ∏' w, adjointFiniteRatio S τ d L σ A adjointZetaOne adjointZetaTwo g w : ℂ) := by
  obtain ⟨E,hE,e⟩ := ideal_places (trace_different_nonzero F)
  have h : HasProd (fun w : P => ((differentScale dF w).toReal : ℂ))
      (↑((Real.sqrt (absDiscWW F))⁻¹) : ℂ) := by
    have hh := hasProd_prod_of_ne_finset_one (s := E)
      (f := fun w : P => ((differentScale dF w).toReal : ℂ))
      (fun w hw => by simp [differentScale,hE w hw])
    rw [← Complex.ofReal_prod,← ENNReal.toReal_prod,different_volume,e,
      different_norm_discriminant,ENNReal.toReal_ofReal (by positivity)] at hh
    exact hh
  rw [show adjointMVFinite S τ d L σ A g μ δ = (fun w => ((differentScale dF w).toReal : ℂ)) *
      adjointFiniteRatio S τ d L σ A adjointZetaOne adjointZetaTwo g from
    funext (adjoint_mv_place S τ d L σ A g μ δ hμ)]
  exact h.mul (adjoint_finite_hasProd S τ d L σ A adjointZetaOne adjointZetaTwo g).multipliable.hasProd

end Finite

/-- Absorb the tensor scalar at any one real place. This formula is
independent of the choice, and also holds for the zero scalar. -/
theorem adjoint_mv_scalar (v₀ : V) (ρ : ℂ) (n : V → ℕ) (R B : V → ℝ)
    (m : V → Measure ℝˣ) [∀ v, (m v).IsHaarMeasure]
    (hm : ∀ v, m v (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2)) :
    (∏ v, (∫ y : ℝˣ, ‖(if v = v₀ then ρ else 1) *
        lowestWhittaker ((n v+1)/2) y.val‖^2 ∂m v) / (R v * B v)) =
      ‖ρ‖^2 * ∏ v, (∫ y : ℝˣ, ‖lowestWhittaker ((n v+1)/2) y.val‖^2
        ∂mixedRealUnitsMeasure) / (R v * B v) := by
  have he (v : V) : m v = mixedRealUnitsMeasure := mixed_real_unit_window_unique _ (hm v)
  simp_rw [he, norm_mul, mul_pow, integral_const_mul, mul_div_assoc]
  rw [prod_mul_distrib]
  congr 1
  rw [prod_eq_single v₀]
  · simp
  · intro v _ h
    simp [h]
  · simp

theorem adjoint_scale_cancel {c D : ℝ} (hc : c ≠ 0) (hD : D ≠ 0)
    (x y z a b r : ℝ) :
    2 * x * D / y * z * (r * a) * (D⁻¹ * b) = c * (2*x/y/c*r*z*a*b) := by
  simp only [div_eq_mul_inv]
  linear_combination 2*x*y⁻¹*z*a*b*r * (mul_inv_cancel₀ hD) -
    2*x*y⁻¹*z*a*b*r * (mul_inv_cancel₀ hc)

section Global
variable {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (η₀ η₁ : Measure G) [η₀.IsHaarMeasure] [η₁.IsHaarMeasure]

/-- The same Haar comparison works on every common fundamental domain,
for every vector in every representation. η₀ is the manuscript measure,
η₁ is that of Michel–Venkatesh. -/
theorem adjoint_haar_domain (u : Set G) (φ : G → ℂ) :
    (∫ x in u, ‖φ x‖^2 ∂η₁) =
      (Measure.haarScalarFactor η₁ η₀ : ℝ) * (∫ x in u, ‖φ x‖^2 ∂η₀) := by
  conv => lhs; rw [Measure.isMulLeftInvariant_eq_smul η₁ η₀]
  rw [Measure.restrict_smul,integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul]

/-- ξ₂ is ξ_F(2) and ξ₁ the residue at one in (2.5).
The square root of the discriminant in (2.5) cancels the product of
changes of unit volume, including at spherical primes of the different. -/
def adjointMVConstant (ξ₂ ξ₁ : ℝ) :=
  (2*ξ₂/ξ₁) / (Measure.haarScalarFactor η₁ η₀ : ℝ)

omit [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem adjoint_mv_constant_pos {ξ₂ ξ₁ : ℝ} (h₂ : 0 < ξ₂) (h₁ : 0 < ξ₁) :
    0 < adjointMVConstant η₀ η₁ ξ₂ ξ₁ := by
  exact div_pos (div_pos (mul_pos (by norm_num) h₂) h₁)
    (by exact_mod_cast Measure.haarScalarFactor_pos_of_isHaarMeasure η₁ η₀)

/-- Exact equivalence on unit vectors. The left proposition is the
cuspidal formula for the specified Whittaker tensor, *before* Haar
and scalar conversion. The right is the premise for the event and
enlargement lemmas, taking Λ to be the unchanged completed value. -/
theorem adjoint_mv_comparison (u : Set G) (φ : G → ℂ)
    (hφ : (∫ x in u, ‖φ x‖^2 ∂η₀) = 1)
    (ξ₂ ξ₁ Λ : ℝ) (v₀ : V) (ρ : ℂ) (n : V → ℕ) (R B : V → ℝ)
    (m : V → Measure ℝˣ) [∀ v, (m v).IsHaarMeasure]
    (hm : ∀ v, m v (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (S : Finset P) (τ : ∀ w : P, fieldAt w → ℂ) (d : P → ℕ)
    (L : ∀ w : S, TracePlace w.val (τ w.val) (d w.val))
    (σ : ∀ w : S, (L w).D.Ω) (A : P → ℝ)
    (g : ∀ w : P, w ∉ S → AdjointGoodData w)
    (μ : ∀ w : P, Measure (fieldAt w)ˣ) [∀ w, (μ w).IsHaarMeasure]
    (δ : ∀ w : P, (fieldAt w)ˣ)
    (hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) = differentScale dF w) :
    ((∫ x in u, ‖φ x‖^2 ∂η₁) =
      2 * ξ₂ * Real.sqrt (absDiscWW F) / ξ₁ * Λ *
      (∏ v, (∫ y : ℝˣ, ‖(if v = v₀ then ρ else 1) *
        lowestWhittaker ((n v+1)/2) y.val‖^2 ∂m v) / (R v * B v)) *
      (∏' w, adjointMVFinite S τ d L σ A g μ δ w).re) ↔
    (1 = adjointMVConstant η₀ η₁ ξ₂ ξ₁ * ‖ρ‖^2 * Λ *
      (∏ v, (∫ y : ℝˣ, ‖lowestWhittaker ((n v+1)/2) y.val‖^2
        ∂mixedRealUnitsMeasure) / (R v * B v)) *
      (∏' w, adjointFiniteRatio S τ d L σ A adjointZetaOne adjointZetaTwo g w).re) := by
  have hD := (Real.sqrt_pos.mpr (zero_lt_one.trans_le (disc_bound F))).ne'
  have hc : (Measure.haarScalarFactor η₁ η₀ : ℝ) ≠ 0 := by
    exact_mod_cast (Measure.haarScalarFactor_pos_of_isHaarMeasure η₁ η₀).ne'
  rw [adjoint_haar_domain η₀ η₁ u φ,hφ,mul_one,adjoint_mv_scalar v₀ ρ n R B m hm,
    (adjoint_mv_product S τ d L σ A g μ δ hμ).tprod_eq,Complex.re_ofReal_mul,
    adjointMVConstant]
  conv_rhs => rw [← mul_right_inj' hc, mul_one]
  apply iff_of_eq
  apply congrArg (fun z : ℝ => (Measure.haarScalarFactor η₁ η₀ : ℝ) = z)
  exact adjoint_scale_cancel hc hD _ _ _ _ _ _

end Global
end QuadraticTwists.Hilbert.Hecke
