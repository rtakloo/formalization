import HilbertWWGoodFactor
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! §25. Absolute domination at an exceptional place. The fixed translations
are already incorporated in f. The spherical tests are normalized as in
good_ww_factor. Nonnegative coefficients absorb their scalar normalizations. -/
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Finset

theorem exceptional_mass {U ι : Type} [MeasurableSpace U] {μ : Measure U}
    (s : Finset ι) (r : ι → ℕ) (c : ι → ℝ) (b : ℝ)
    (f : U → ℂ) (g : ι → U → ℂ) (hf : AEStronglyMeasurable f μ)
    (hc : ∀ i ∈ s, 0 ≤ c i)
    (hg : ∀ i ∈ s, Integrable (g i) μ ∧
      massIntegral μ (g i) ≤ ((r i:ℝ)+1)*Real.sqrt b)
    (h : ∀ᵐ z ∂μ, ‖f z‖ ≤ ∑ i ∈ s, c i * ‖g i z‖) :
    Integrable f μ ∧ massIntegral μ f ≤ (∑ i ∈ s, c i * ((r i:ℝ)+1))*Real.sqrt b := by
  have hi := fun i h => (hg i h).1.norm.const_mul (c i)
  have H := integrable_finset_sum s hi
  have hfi : Integrable f μ := H.mono' hf h
  refine ⟨hfi,(integral_mono_ae hfi.norm H h).trans ?_⟩
  rw [integral_finset_sum s hi,sum_mul]
  refine sum_le_sum fun i h' => ?_
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg i h').2 (hc i h')

theorem exceptional_budget {P : Type} [DecidableEq P] (T E : Finset P)
    (d : P → ℝ) (hd : ∀ w ∈ T, 0 ≤ d w) (hu : ∀ w ∈ T, w ∉ E → d w ≤ 1) :
    ∏ w ∈ T, d w ≤ ∏ w ∈ E, max 1 (d w) := by
  rw [← prod_sdiff (inter_subset_left (s₂ := E) : T ∩ E ⊆ T) (f := d),mul_comm,sdiff_inter_self_left]
  refine (mul_le_of_le_one_right (prod_nonneg fun w hw => hd w (mem_inter.mp hw).1)
    (prod_le_one (fun w hw => hd w (mem_sdiff.mp hw).1)
      (fun w hw => hu w (mem_sdiff.mp hw).1 (mem_sdiff.mp hw).2))).trans ?_
  refine (prod_le_prod (fun w hw => hd w (mem_inter.mp hw).1)
    (fun w _ => le_max_right 1 (d w))).trans ?_
  rw [← prod_sdiff (inter_subset_right : T ∩ E ⊆ E) (f := fun w => max 1 (d w))]
  exact le_mul_of_one_le_left (prod_nonneg fun _ _ => zero_le_one.trans (le_max_left _ _))
    (by simpa only [prod_const_one] using
      (prod_le_prod (s := E \ (T ∩ E)) (f := fun _ => (1:ℝ)) (g := fun w => max 1 (d w))
        (fun _ _ => zero_le_one) (fun _ _ => le_max_left _ _)))

end QuadraticTwists.Hilbert.Hecke
