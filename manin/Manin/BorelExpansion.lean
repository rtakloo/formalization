import Manin.KernelTranslations
import Manin.LocalizedTests
import Manin.GoodVolumes

/-! §3, (3.5). Recover the locally finite convolution on bounded Borel
sets from its action on continuous compactly supported tests. -/

namespace Manin
open MeasureTheory Set
open scoped BoundedContinuousFunction

variable {I α Y : Type*} [Fintype I] [MeasurableSpace Y] {μ : Measure Y}
    {u : Y → I → ℝ} {χ : Y → ℂ} {ℓ : α → I → ℝ} {a : α → ℂ}
    {A : ((I → ℝ) →ᵇ ℂ) →L[ℂ] ((I → ℝ) →ᵇ ℂ)} {m : ComplexMeasure (I → ℝ)}

theorem borel_expansion_of_compact_tests (hu : Measurable u)
    (hi : ∀ ψ : (I → ℝ) → ℂ, Continuous ψ → HasCompactSupport ψ →
      Integrable (fun y => χ y * ψ (u y)) μ)
    (hm : KernelMeasure A m) (hl : RespectsLowerSets A)
    (hf : ∀ b, {i | ℓ i ≤ b}.Finite)
    (h : ∀ ψ : (I → ℝ) → ℂ, Continuous ψ → HasCompactSupport ψ →
      ∃ D : (I → ℝ) →ᵇ ℂ, (∀ t, D t = ∑' i, a i * ψ (ℓ i - t)) ∧
        (∫ y, χ y * ψ (u y) ∂μ) = A D 0)
    {s : Set (I → ℝ)} (hs : MeasurableSet s) (hb : Bornology.IsBounded s) :
    HasSum (fun i => a i * m ((fun x => x + ℓ i) ⁻¹' s))
      (∫ y in u ⁻¹' s, χ y ∂μ) := by
  obtain ⟨g,hg,hk,h1⟩ := exists_compact_cutoff_of_bounded hb
  obtain ⟨T,hT⟩ := exists_lower_ideal_window hf hk 0
  have ht : ∀ i ∉ T, a i * m ((fun x => x + ℓ i) ⁻¹' s) = 0 := by
    intro i hi
    have hd : Disjoint ((fun x => x + ℓ i) ⁻¹' s) (Ici (0 : I → ℝ)) := by
      refine Set.disjoint_left.mpr fun x hx hx' => ?_
      have hz := hT (-x) (neg_nonpos.mpr hx') i hi
      rw [sub_neg_eq_add, add_comm] at hz
      exact one_ne_zero ((show g (x + ℓ i) = 1 from h1 hx).symm.trans hz)
    have hmℓ : Measurable (fun x => x + ℓ i) := measurable_id.add_const _
    rw [kernelMeasure_orthant hm hl isClosed_Ici
      (hmℓ hs) hd,mul_zero]
  have he := kernelMeasure_finite_translates hm ℓ a T
  obtain ⟨Z,mZ,ν,v,ξ,hv,hξ,hA,hM⟩ := he
  have hlocal : Integrable (fun z => ξ z * g (v z)) ν := by
    obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hg
    exact integrable_box_test_mul hv hξ
      (BoundedContinuousFunction.ofNormedAddCommGroup g hg C hC)
  have htest (ψ : (I → ℝ) → ℂ) (hc : Continuous ψ) (hp : HasCompactSupport ψ)
      (hz : EqOn ψ 0 {x | g x = 0}) :
      (∫ y, χ y * ψ (u y) ∂μ) = ∫ z, ξ z * ψ (v z) ∂ν := by
    obtain ⟨D,hD,hd⟩ := h ψ hc hp
    obtain ⟨F,hF⟩ := exists_reflected_test hc hp
    have heq := hA F 0
    simp only [zero_sub,hF,neg_neg] at heq
    rw [hd,← heq]
    apply hl
    intro t ht
    let ev : (((I → ℝ) →ᵇ ℂ) →L[ℂ] ((I → ℝ) →ᵇ ℂ)) →+ ℂ :=
      { toFun := fun B => B F t, map_zero' := rfl, map_add' := fun _ _ => rfl }
    change D t = ev (∑ i ∈ T, atomShift (ℓ i) (a i))
    rw [hD,map_sum]
    rw [tsum_eq_sum (s := T) (fun i hnot => mul_eq_zero_of_right _ (hz (hT t ht i hnot)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = atomShift (ℓ i) (a i) F t
    rw [atomShift_apply,hF,neg_sub]
  rw [← indicator_integral_eq_setIntegral_preimage hu hs,
    indicator_integral_eq_of_localized_tests hu hv hg hk (hi g hg hk) hlocal htest hs h1,
    ← boxMeasure_apply hv hξ hs,← hM,finite_translates_apply ℓ a T m hs]
  exact hasSum_sum_of_ne_finset_zero ht

end Manin
