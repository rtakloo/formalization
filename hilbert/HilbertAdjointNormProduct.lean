import HilbertAdjointSphericalVector
import HilbertAdjointRealNorm
import HilbertAdjointUnitNorm

/-! §29, v1 lines 6730–6755. Exact local factor evaluation for every
finite set of good places. No limit of partial Euler products at one
is used. The global Whittaker norm formula remains external. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper
variable {F : Type} [Field F] [NumberField F]
set_option maxHeartbeats 600000

/-- The quotient by ζ(1)L(1,Ad)/ζ(2) is one, including coincident roots. -/
theorem adjoint_good_cancel (α r : ℂ) (ha : ‖α‖ = 1) (hr : ‖r‖ < 1) :
    let D := (1-α^2*r)*(1-r)*(1-(α⁻¹)^2*r)
    ((1+r)/D) / ((1-r)⁻¹ * D⁻¹ / (1-r^2)⁻¹) = 1 := by
  intro D
  have h {z : ℂ} (hz : ‖z‖ < 1) : 1-z ≠ 0 := sub_ne_zero.mpr (by
    intro e
    rw [← e,norm_one] at hz
    exact lt_irrefl _ hz)
  have hp : 1+r ≠ 0 := by simpa using h (z := -r) (by simpa)
  have hd : D ≠ 0 := mul_ne_zero (mul_ne_zero (h (by simpa [norm_mul,norm_pow,ha] using hr))
    (h hr)) (h (by simpa [norm_mul,norm_pow,norm_inv,ha] using hr))
  rw [div_eq_mul_inv ((1-r)⁻¹ * D⁻¹),inv_inv,
    show 1-r^2 = (1-r)*(1+r) by ring, ← mul_assoc,
    mul_right_comm (1-r)⁻¹, inv_mul_cancel₀ (h hr), one_mul, mul_comm D⁻¹,
    ← div_eq_mul_inv, div_self (div_ne_zero hp hd)]

structure AdjointGoodData (w : FinitePlace F) where
  X : Type
  [ng : NormedAddCommGroup X]
  [ip : InnerProductSpace ℂ X]
  h : X
  T : NewvectorTable X h 0
  u : T.ι
  α : ℂˣ
  ha : ‖(α:ℂ)‖ = 1
  hq : T.q = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
  hb : T.b = ((α:ℂ)+(α:ℂ)⁻¹) * (Real.sqrt T.q:ℂ)⁻¹
  ν : Measure (fieldAt w)ˣ
  [haar : ν.IsHaarMeasure]
  mass : ν (Units.val ⁻¹' unitShell w) = 1

attribute [instance] AdjointGoodData.ng AdjointGoodData.ip AdjointGoodData.haar

def adjointGoodRatio (w : FinitePlace F) (g : AdjointGoodData w) : ℂ :=
  let r := (↑(Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) : ℂ)⁻¹
  let α := (g.α:ℂ)
  let D := (1-α^2*r)*(1-r)*(1-(α⁻¹)^2*r)
  (↑(∫ y, ‖adjointNewvector w g.T g.u y‖^2 ∂g.ν) : ℂ) /
    ((1-r)⁻¹ * D⁻¹ / (1-r^2)⁻¹)

theorem adjoint_good_ratio (w : FinitePlace F) (g : AdjointGoodData w) :
    adjointGoodRatio w g = 1 := by
  have hp : 1 < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have e := (adjoint_spherical_vector w g.T g.u g.α g.ha g.hq
    (by rw [← g.hq]; exact g.hb) g.ν g.mass).2.2
  unfold adjointGoodRatio
  dsimp only
  rw [e]
  apply adjoint_good_cancel _ _ g.ha
  rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact inv_lt_one_of_one_lt₀ hp

/-- R is the archimedean ζ(1)/ζ(2) quotient. Z and W stand for
the incomplete zeta at two and the incomplete adjoint divided by Z.
The product of inverse R factors is retained as a field constant. -/
theorem adjoint_norm_product (S : Finset (FinitePlace F))
    (τ : ∀ w : FinitePlace F, fieldAt w → ℂ) (d : FinitePlace F → ℕ)
    (L : ∀ w : S, TracePlace w.val (τ w.val) (d w.val))
    (σ : ∀ w : S, (L w).D.Ω) (A z₁ z₂ : FinitePlace F → ℝ)
    (ha : ∀ w ∈ S, A w ≠ 0)
    (k : InfinitePlace F → ℕ) (hk : ∀ v, 0 < k v) (he : ∀ v, Even (k v))
    (B R : InfinitePlace F → ℝ) (hb : ∀ v, B v ≠ 0)
    (G : Finset {w : FinitePlace F // w ∉ S})
    (g : ∀ w : G, AdjointGoodData w.val.val)
    (Z W c ρ₂ : ℝ) :
    c * ρ₂ * ((Z * W) * (∏ w ∈ S, A w) * (∏ v, B v)) *
      (∏ v, (∫ y : ℝˣ, ‖lowestWhittaker (k v/2) y.val‖^2 ∂mixedRealUnitsMeasure) /
        (R v * B v)) *
      (∏ w : S, (∫ y, ‖whittakerAt w.val (L w) (σ w) ((L w).h (σ w)) y‖^2 ∂(L w).P.ν) /
        (z₁ w.val * A w.val / z₂ w.val)) *
      (∏ w : G, adjointGoodRatio w.val.val (g w)).re =
    (c * ∏ v, (R v)⁻¹) * ρ₂ * (∏ v, Real.Gamma (k v) / (4 * Real.pi)^k v) *
      ((Z * ∏ w ∈ S, z₂ w) / (∏ w ∈ S, z₁ w)) * W := by
  have arch : (∏ v, B v) * (∏ v, (∫ y : ℝˣ,
      ‖lowestWhittaker (k v/2) y.val‖^2 ∂mixedRealUnitsMeasure) / (R v * B v)) =
      (∏ v, (R v)⁻¹) * (∏ v, Real.Gamma (k v) / (4 * Real.pi)^k v) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun v _ => ?_
    have e : (∫ y : ℝˣ, ‖lowestWhittaker (k v/2) y.val‖^2 ∂mixedRealUnitsMeasure) =
        Real.Gamma (k v) / (4 * Real.pi)^k v := (adjoint_real_norm _ (hk v) (he v)).2
    rw [e,← div_div,mul_div_cancel₀ _ (hb v),div_eq_mul_inv _ (R v),mul_comm]
  simp only [adjoint_good_ratio, prod_const_one, Complex.one_re, mul_one]
  rw [mul_assoc (c * ρ₂) _ (∏ v, _),mul_assoc (Z * W * _) _ _,arch,
    mul_div_assoc Z,← adjoint_unit_product S τ d L σ A z₁ z₂ ha]
  ring

end QuadraticTwists.Hilbert.Hecke
