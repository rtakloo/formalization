import HilbertWhittakerReference
import HilbertWhittakerProduct
import HilbertWhittakerAxis

/-! §24, first equality of (coeff). The all-g input is the Eulerian
property in Cogdell, Lectures on Integral Representations of L-functions,
§1.1.1, pp. 1–3, for a smooth decomposable cusp form. One scalar accounts
for the common normalization of the chosen models. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter
open scoped Classical ComplexConjugate
variable {F : Type} [Field F] [NumberField F]
attribute [local instance] adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
  localMeas localBorel localProper hHaar finiteGroupTop
set_option maxHeartbeats 950000
variable (E : Finset (FinitePlace F))
    (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (σ : ∀ w (hw : w ∈ E), (L w hw).D.Ω)
    (W : ∀ w : FinitePlace F, LocalPGL (fieldAt w) → ℂ)
    (good : ∀ w ∉ E, ∀ k ∈ unitAt w, W w k = 1)
    (shell : ∀ w (hw : w ∈ E) y (hy : y ≠ 0), W w (shiftAt w y hy) =
      whittakerAt w (L w hw) (σ w hw) ((L w hw).h (σ w hw)) y)

include good in
theorem whittaker_finite_support (g : FinitePGL F) :
    (Function.mulSupport fun w => W w (g w)).Finite := by
  have hg : ∀ᶠ w in cofinite, g w ∈ unitAt w := g.property
  refine (E.finite_toSet.union (eventually_cofinite.mp hg)).subset ?_
  intro w hw
  by_cases he : w ∈ E
  · exact Or.inl he
  exact Or.inr (fun hk => hw (good w he _ hk))

include good shell in
theorem whittaker_shift_factor (w : FinitePlace F) :
    W w (finiteShift E τ L w) = 1 := by
  by_cases hw : w ∈ E
  · rw [show finiteShift E τ L w = deltaClass w (L w hw) from dif_pos hw,
      deltaClass,shell w hw,whittaker_shell_value]
  rw [show finiteShift E τ L w = 1 from dif_neg hw]
  exact good w hw _ (integralPGL (fieldAt w)).one_mem

variable [IsTotallyReal F]
variable (ψ : AdeleRing (𝓞 F) F → ℂ) (μ : Measure (AdeleRing (𝓞 F) F))
    (s : Set (AdeleRing (𝓞 F) F)) (φ : TraceQuotient F → ℂ)
    (R : InfinitePlace F → RealPGL → ℂ) (ρ : ℂ)
    (factor : ∀ g : TraceGroup F, whittakerAxis ψ μ s φ g =
      ρ * ((∏ᶠ w, W w (g.1 w)) * ∏ v, R v (g.2 v)))
    (l : InfinitePlace F → ℕ)
    (lowest : ∀ v, R v 1 = lowestWhittaker (l v) 1)

include good shell factor lowest in
theorem whittaker_coefficient :
    (∫ x in s, conj (ψ x) * φ (traceAxis E τ L x) ∂μ) =
      ρ * (Real.exp (-2*Real.pi*Module.finrank ℚ F) : ℂ) := by
  rw [← whittakerAxis_delta,factor]
  change ρ * ((∏ᶠ w, W w (finiteShift E τ L w)) * ∏ v, R v 1) = _
  simp only [whittaker_shift_factor E τ L σ W good shell,finprod_one,one_mul,lowest,
    lowest_whittaker_product,InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyReal.nrComplexPlaces_eq_zero,add_zero,IsTotallyReal.finrank F]

include good shell factor lowest in
theorem whittaker_scalar :
    ρ = (∫ x in s, conj (ψ x) * φ (traceAxis E τ L x) ∂μ) /
      (Real.exp (-2*Real.pi*Module.finrank ℚ F) : ℂ) := by
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))).mpr
  exact (whittaker_coefficient E τ L σ W good shell ψ μ s φ R ρ factor l lowest).symm

include good shell factor in
theorem whittaker_unshifted_zero (w : FinitePlace F) (hw : w ∈ E)
    (hd : 0 < localExponent (differentIdeal ℤ (𝓞 F)) w) :
    whittakerAxis ψ μ s φ 1 = 0 := by
  have ho : shiftAt w 1 one_ne_zero = 1 := by
    rw [shiftAt,pglAt_lift]
    refine Eq.trans (congrArg localClass ?_) (map_one localClass)
    apply Units.ext
    change diagAt w 1 = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagAt]
  have hz : W w 1 = 0 := by
    rw [← ho,shell w hw,whittaker_raw_one_zero w _ _ hd]
  rw [factor]
  change ρ * ((∏ᶠ w, W w ((1 : FinitePGL F) w)) * ∏ v, R v 1) = 0
  rw [finprod_eq_zero _ w hz (whittaker_finite_support E W good (1 : FinitePGL F)),
    zero_mul,mul_zero]

end QuadraticTwists.Hilbert.Hecke
