import Manin.BigRatio
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Theorem 10.1, Step 1. Insert a unit set of height one in a
product of local and remaining coordinates. Then apply Tonelli
and a uniform bound for the ratio of two global volumes. -/
namespace Manin
open MeasureTheory Set
open scoped ENNReal

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Z) [SFinite ν]
    (H : X → ℝ) (h : Z → ℝ)
    (D : ℝ → Set (X × Z)) (hd : ∀ B x z, (x,z) ∈ D B ↔ H x * h z ≤ B)
    {U : Set X} (hu : μ U = 1) (hU : ∀ x ∈ U, H x = 1)

include hd hu hU in
theorem big_volume_delete (R : ℝ) :
    ν {z | h z ≤ R} ≤ (μ.prod ν) (D R) := by
  have hs : U ×ˢ {z | h z ≤ R} ⊆ D R := by
    rintro ⟨x,z⟩ ⟨hx,hz⟩
    rw [hd,hU x hx,one_mul]
    exact hz
  simpa only [Measure.prod_prod,hu,one_mul] using measure_mono (μ := μ.prod ν) hs

include hd hu hU in
theorem big_product_tail {C a B w : ℝ} (hc : 0 < C) (hw : 0 ≤ w)
    (hfin : ∀ R, (μ.prod ν) (D R) ≠ ∞) (hm : MeasurableSet (D B))
    (hr : ∀ t : ℝ, 1 ≤ t →
      (μ.prod ν).real (D (B/t)) ≤ C * t^(-a) * (μ.prod ν).real (D B))
    (S : Set X) (hs : MeasurableSet S) (h1 : ∀ x ∈ S, 1 ≤ H x)
    (ht : ∫⁻ x in S, ENNReal.ofReal (H x ^ (-a)) ∂μ ≤ ENNReal.ofReal w) :
    (μ.prod ν).real (D B ∩ Prod.fst ⁻¹' S) ≤ (C*w) * (μ.prod ν).real (D B) := by
  let K := C * (μ.prod ν).real (D B)
  have hk : 0 ≤ K := mul_nonneg hc.le measureReal_nonneg
  let f := fun x => ENNReal.ofReal (H x ^ (-a))
  have hb : (μ.prod ν) (D B ∩ Prod.fst ⁻¹' S) ≤ ENNReal.ofReal w * ENNReal.ofReal K := by
    rw [Measure.prod_apply (hm.inter (measurable_fst hs))]
    refine le_trans ?_ (mul_le_mul_right' ht (ENNReal.ofReal K))
    change _ ≤ (∫⁻ x in S, f x ∂μ) * ENNReal.ofReal K
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,← lintegral_indicator hs]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      have hp := zero_lt_one.trans_le (h1 x hx)
      have sub : Prod.mk x ⁻¹' (D B ∩ Prod.fst ⁻¹' S) ⊆ {z | h z ≤ B / H x} :=
        fun z hz => (le_div_iff₀' hp).mpr ((hd B x z).mp hz.1)
      refine (measure_mono sub).trans ((big_volume_delete μ ν H h D hd hu hU (B/H x)).trans ?_)
      have he := hr (H x) (h1 x hx)
      rw [show C * H x ^ (-a) * (μ.prod ν).real (D B) = H x ^ (-a) * K by
        unfold K; ring] at he
      have he' := ENNReal.ofReal_le_ofReal he
      rw [measureReal_def,ENNReal.ofReal_toReal (hfin _), ENNReal.ofReal_mul
        (Real.rpow_pos_of_pos hp _).le] at he'
      exact he'
    · have hz : Prod.mk x ⁻¹' (D B ∩ Prod.fst ⁻¹' S) = ∅ :=
        eq_empty_of_forall_not_mem fun _ h => hx h.2
      rw [hz,measure_empty]
      exact zero_le _
  have ht' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top) hb
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hw,ENNReal.toReal_ofReal hk] at ht'
  exact ht'.trans_eq (by unfold K; ring)

end Manin
