import Manin.PeyreVolume

/-! Corollary 6.4. The character group of a unipotent group is trivial.
The boundary correction is the product of the local zeta factors. -/

namespace Manin
open MeasureTheory Set IsDedekindDomain
open scoped NumberField NNReal

variable {Ω : Type} {Y : Ω → Type*} [∀ v, TopologicalSpace (Y v)]
    [∀ v, MeasurableSpace (Y v)]
    {μ : ∀ v, Measure (Y v)} {φ : ∀ v, C(Y v, ℂ)}

theorem nil_factor_integral {X A : Type*} [MeasurableSpace X] [TopologicalSpace A]
    [MeasurableSpace A] [BorelSpace A] {ν : Measure X} {m : Measure A}
    {r : X → A} (hr : Measurable r) (f : C(A,ℂ)) {c₀ : ℝ≥0} {z : ℂ}
    (hl : (c₀ : ℂ) = z⁻¹) (hm : m = c₀ • ν.map r) :
    (∫ y, f y ∂m) = z⁻¹ * ∫ x, f (r x) ∂ν := by
  rw [hm, integral_smul_nnreal_measure, integral_map hr.aemeasurable
    f.continuous.measurable.aestronglyMeasurable, NNReal.smul_def, Complex.real_smul]
  rw [hl]

omit [∀ v, MeasurableSpace (Y v)] in
theorem nil_exceptional_product {J : Type} [Fintype J] (e : (J ⊕ ℕ) ≃ Ω)
    {s : Finset Ω} (hs : ∀ n, e (.inr n) ∉ s)
    (hφ : ∀ v ∉ s, ∀ z, φ v z = 1) (y : ∀ v, Y v) :
    ∏ v ∈ s, φ v (y v) = ∏ j : J, φ (e (.inl j)) (y (e (.inl j))) := by
  classical
  let g := fun j : J => e (.inl j)
  have hg : Function.Injective g := e.injective.comp Sum.inl_injective
  have hsub : s ⊆ Finset.univ.image g := by
    intro v hv
    obtain ⟨j,rfl⟩ := e.surjective v
    cases j with
    | inl j => exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    | inr n => exact (hs n hv).elim
  rw [Finset.prod_subset hsub (fun v _ hv => hφ v hv _), Finset.prod_image hg.injOn]

variable {K : Type} [Field K] [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))}
    {V : ℕ → HeightOneSpectrum (𝓞 K)} {I T : Type} [Fintype I]
    (F : I → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]

theorem nil_productFactors (e : ((↥S ⊕ T) ⊕ ℕ) ≃ Ω)
    {c pX : ℝ≥0} {ρ : I → ℝ} {g : (↥S ⊕ T) → ℂ} {a : ℕ → ℂ}
    (hpX : (pX : ℝ) = (c : ℝ) * ∏ j, ρ j)
    (he : ∀ j, (∫ y, φ (e (.inl j)) y ∂μ (e (.inl j))) =
      (boundaryZeta (V := V) F (.inl j))⁻¹ * g j)
    (hg : ∀ n, (∫ y, φ (e (.inr n)) y ∂μ (e (.inr n))) =
      (boundaryZeta (S := S) (T := T) (V := V) F (.inr n))⁻¹ * a n) :
    ProductFactors T F V c ρ g a ((pX : ℂ) * ∏' v, ∫ y, φ v y ∂μ v) := by
  refine ⟨Ω,e,fun _ => 1, fun v => boundaryZeta (V := V) F (e.symm v),
    fun v => Sum.elim g a (e.symm v),fun v => ∫ y, φ v y ∂μ v, pX, ?_, ?_, ?_, hpX, rfl⟩
  · intro j
    simp only [e.symm_apply_apply,one_mul]
  · intro j
    simp only [e.symm_apply_apply,inv_one,one_mul]
  · intro v
    obtain ⟨j,rfl⟩ := e.surjective v
    simp only [e.symm_apply_apply]
    cases j with
    | inl j => exact he j
    | inr n => exact hg n

end Manin
