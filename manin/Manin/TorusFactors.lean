import Manin.PeyreVolume

/-! §7 and Lemma 8.3. The local torus factor multiplies the raw
orbit measure. At the boundary its reciprocal is part of the Picard
factor. The single global coefficient is the torus residue times
the coefficient of Peyre's measure. -/

namespace Manin
open MeasureTheory Set IsDedekindDomain
open scoped NumberField NNReal

variable {K : Type} [Field K] [NumberField K]
    {I T : Type} [Fintype I] (F : I → Type)
    [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    {S : Finset (HeightOneSpectrum (𝓞 K))} {V : ℕ → HeightOneSpectrum (𝓞 K)}
    {Ω : Type} {c pX ρT : ℝ≥0} {ρ : I → ℝ}
    {g : (↥S ⊕ T) → ℂ} {a : ℕ → ℂ} {lT lX raw w : Ω → ℂ}

theorem torus_product_factors (e : ((↥S ⊕ T) ⊕ ℕ) ≃ Ω)
    (hx : ∀ j, lX (e j) = boundaryZeta (V := V) F j / lT (e j))
    (hr : ∀ j, Sum.elim g a j = lT (e j) * raw (e j))
    (hw : ∀ v, w v = (lX v)⁻¹ * raw v)
    (hp : (pX : ℝ) = (c : ℝ) * (∏ j, ρ j) / (ρT : ℝ)) (ht : 0 < ρT) :
    ProductFactors T F V c ρ g a ((ρT : ℂ) * ((pX : ℂ) * ∏' v, w v)) := by
  refine ⟨Ω,e,fun v => (lT v)⁻¹,lX,raw,w,(ρT : ℝ) * pX,?_,?_,hw,?_,?_⟩
  · intro j
    rw [hx, div_eq_mul_inv, mul_comm]
  · intro j
    rw [hr,inv_inv]
  · rw [hp, mul_comm,div_mul_cancel₀ _ (show (ρT : ℝ) ≠ 0 from (NNReal.coe_pos.mpr ht).ne')]
  · rw [Complex.ofReal_mul,mul_assoc]

variable {X : Ω → Type*} [∀ v, MeasurableSpace (X v)]
    {μ : ∀ v, Measure (X v)} [∀ v, IsFiniteMeasure (μ v)]
    (hμ : ∀ v, μ v ≠ 0) {Z : Type*} [MeasurableSpace Z]
    {r : (∀ v, X v) → Z} {M : ℝ≥0}

theorem torus_peyre_scale (f : Z → ℂ) :
    (∫ z, f z ∂peyreMeasure (ρT * pX) M r hμ) =
      (ρT : ℂ) * (∫ z, f z ∂peyreMeasure pX M r hμ) := by
  simp only [peyreMeasure, mul_assoc, mul_smul, integral_smul_nnreal_measure,
    NNReal.smul_def, Complex.real_smul]

end Manin
