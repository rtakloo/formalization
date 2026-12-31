import Manin.UnitarySchwartz
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The infinite test on the mixed real vector space. Empty products
are allowed, including in the Gaussian norm calculation. -/

namespace Manin
open NumberField InfinitePlace
open scoped Real ComplexConjugate Classical

private theorem add_forms {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : SchwartzMap E ℂ) (L : ι → E →L[ℝ] ℂ) (n : ι → ℕ) (S : Finset ι) :
    ∃ g : SchwartzMap E ℂ, ∀ x, g x = (∏ i ∈ S, L i x ^ n i) * f x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨f, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨g, hg⟩ := ih
    obtain ⟨h, hh⟩ := unitary_schwartz_mul_pow g (L a) (n a)
    exact ⟨h, fun x => by rw [hh, hg, Finset.prod_insert ha, mul_assoc]⟩

private theorem mixed_gaussian {R C : Type} [Fintype R] [Fintype C] :
    ∃ f : SchwartzMap ((R → ℝ) × (C → ℂ)) ℂ, ∀ x,
      f x = (∏ i, (Real.exp (-π * (x.1 i) ^ 2) : ℂ)) *
        ∏ j, (Real.exp (-2 * π * ‖x.2 j‖ ^ 2) : ℂ) := by
  let E := EuclideanSpace ℝ R
  let F := PiLp 2 (fun _ : C => ℂ)
  let e : (R → ℝ) ≃ₗ[ℝ] E := (WithLp.linearEquiv 2 ℝ _).symm
  let d : (C → ℂ) ≃ₗ[ℝ] F := (WithLp.linearEquiv 2 ℝ _).symm
  let c := Real.sqrt 2
  let b := (LinearEquiv.smulOfNeZero ℝ F c (by unfold c; positivity))
  let A : ((R → ℝ) × (C → ℂ)) ≃L[ℝ] WithLp 2 (E × F) :=
    ((e.prodCongr (d.trans b)).trans (WithLp.linearEquiv 2 ℝ _).symm).toContinuousLinearEquiv
  obtain ⟨g, hg⟩ := unitary_gaussian_schwartz (E := WithLp 2 (E × F)) Real.pi_pos
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ A g, fun x => ?_⟩
  change g (A x) = _
  have hs : ‖A x‖ ^ 2 = (∑ i, (x.1 i) ^ 2) + 2 * ∑ j, ‖x.2 j‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖e x.1‖ ^ 2 + ‖c • d x.2‖ ^ 2 = _
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, show c ^ 2 = 2 from Real.sq_sqrt (by norm_num),
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl
  rw [hg, hs, ← Complex.ofReal_prod, ← Complex.ofReal_prod, ← Complex.ofReal_mul,
    ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 2
  ring

theorem unitary_tensor_schwartz {R C : Type} [Fintype R] [Fintype C]
    (δ : R → Bool) (m : C → ℤ) :
    ∃ f : SchwartzMap ((R → ℝ) × (C → ℂ)) ℂ, ∀ x,
      f x = (∏ i, unitaryRealGaussian (δ i) (x.1 i)) *
        ∏ j, unitaryComplexGaussian (m j) (x.2 j) := by
  let L (i : R) : ((R → ℝ) × (C → ℂ)) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _))
  let M (j : C) : ((R → ℝ) × (C → ℂ)) →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ _ _)
  obtain ⟨f, hf⟩ := mixed_gaussian (R := R) (C := C)
  obtain ⟨g, hg⟩ := add_forms f L (fun i => (δ i).toNat) Finset.univ
  obtain ⟨h, hh⟩ := add_forms g M (fun j => (-m j).toNat) Finset.univ
  obtain ⟨k, hk⟩ := add_forms h (fun j => Complex.conjCLE.toContinuousLinearMap.comp (M j))
    (fun j => (m j).toNat) Finset.univ
  refine ⟨k, fun x => ?_⟩
  rw [hk, hh, hg, hf]
  simp only [L, M, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    show ContinuousLinearMap.fst ℝ (R → ℝ) (C → ℂ) x = x.1 from rfl,
    show ContinuousLinearMap.snd ℝ (R → ℝ) (C → ℂ) x = x.2 from rfl, Complex.ofRealCLM_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, unitaryRealGaussian, unitaryComplexGaussian,
    Finset.prod_mul_distrib]
  ring

theorem unitary_gaussian_tensor {K : Type} [Field K] [NumberField K] (d : UnitaryArchData K) :
    ∃ f : SchwartzMap (mixedEmbedding.mixedSpace K) ℂ, ∀ x : InfiniteAdeleRing K,
      unitaryGaussian d x = f (InfiniteAdeleRing.ringEquiv_mixedSpace K x) := by
  obtain ⟨f, hf⟩ := unitary_tensor_schwartz d.parity d.angular
  exact ⟨f, fun x => (hf (InfiniteAdeleRing.ringEquiv_mixedSpace K x)).symm⟩

end Manin
