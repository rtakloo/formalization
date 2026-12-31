import Manin.FromGenerators
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Example 9.4. Compute the quotient volume for a Picard basis A, Δ
with effective cone the positive quadrant and anticanonical class
5A + 4Δ. The transverse coordinate is evaluation on A + Δ. -/

namespace Manin
open MeasureTheory Set

noncomputable def unitary_example_chart : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    ({ toFun := fun t => (t.1+t.2,5*t.1+4*t.2)
       invFun := fun z => (z.2-4*z.1,5*z.1-z.2)
       left_inv := by
         rintro ⟨x,y⟩
         apply Prod.ext <;> dsimp <;> ring
       right_inv := by
         rintro ⟨x,y⟩
         apply Prod.ext <;> dsimp <;> ring
       map_add' := by
         rintro ⟨x,y⟩ ⟨a,b⟩
         apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> ring
       map_smul' := by
         rintro c ⟨x,y⟩
         apply Prod.ext <;> simp <;> ring } : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ))

/-- One shear, a swap and four more shears implement the unimodular
change of coordinates. Each step preserves the product measure. -/
theorem unitary_example_preserving :
    MeasurePreserving unitary_example_chart
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) := by
  let S : ℝ × ℝ → ℝ × ℝ := fun t => (t.1,t.1+t.2)
  have hs : MeasurePreserving S ((volume : Measure ℝ).prod volume)
      ((volume : Measure ℝ).prod volume) :=
    measurePreserving_prod_add volume volume
  have hw : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ)
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) :=
    Measure.measurePreserving_swap
  have he : (unitary_example_chart : ℝ × ℝ → ℝ × ℝ) =
      S ∘ S ∘ S ∘ S ∘ Prod.swap ∘ S := by
    funext t
    refine Prod.ext rfl ?_
    change 5*t.1+4*t.2 = (t.1+t.2)+((t.1+t.2)+((t.1+t.2)+((t.1+t.2)+t.1)))
    ring
  rw [he]
  exact hs.comp (hs.comp (hs.comp (hs.comp (hw.comp hs))))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A Δ : E} {C : Set E} (e : (E →L[ℝ] ℝ) ≃L[ℝ] (ℝ × ℝ))
    (he : ∀ t, e t = (t A,t Δ))

include he in
theorem unitary_example_anticanonical (t : E →L[ℝ] ℝ) :
    (e.trans unitary_example_chart t).2 = t ((5 : ℝ) • A + (4 : ℝ) • Δ) := by
  change 5*(e t).1 + 4*(e t).2 = _
  rw [he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

theorem unitary_example_dual_cone
    (hC : C = {z | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = a • A + b • Δ})
    (t : E →L[ℝ] ℝ) : t ∈ dualRegion C ↔ 0 ≤ t A ∧ 0 ≤ t Δ := by
  rw [hC]
  constructor
  · intro h
    exact ⟨h A ⟨1,0,zero_le_one,le_rfl,by simp⟩, h Δ ⟨0,1,le_rfl,zero_le_one,by simp⟩⟩
  · rintro ⟨ha,hb⟩ _ ⟨a,b,ha',hb',rfl⟩
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact add_nonneg (mul_nonneg ha' ha) (mul_nonneg hb' hb)

include he in
theorem unitary_example_slice
    (hC : C = {z | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = a • A + b • Δ}) :
    sliceDirections (e.trans unitary_example_chart) C = Icc (1/5) (1/4) := by
  ext v
  let t := (e.trans unitary_example_chart).symm (v,1)
  have ht : (t A,t Δ) = (1-4*v,5*v-1) := by
    rw [← he]
    exact e.apply_symm_apply (unitary_example_chart.symm (v,1))
  obtain ⟨hA,hΔ⟩ := Prod.mk.inj ht
  change t ∈ dualRegion C ↔ v ∈ Icc (1/5) (1/4)
  rw [unitary_example_dual_cone hC,hA,hΔ,Set.mem_Icc]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

include he in
theorem unitary_example_alpha [MeasurableSpace (E →L[ℝ] ℝ)] [BorelSpace (E →L[ℝ] ℝ)]
    (dt : Measure (E →L[ℝ] ℝ)) [dt.IsAddHaarMeasure]
    (hdt : dt.map e = (volume : Measure ℝ).prod volume)
    (hC : C = {z | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = a • A + b • Δ}) :
    (quotientSlice dt (e.trans unitary_example_chart) C).real univ = 1 / 20 := by
  have hm : dt.map (e.trans unitary_example_chart) = (volume : Measure ℝ).prod volume := by
    change dt.map (unitary_example_chart ∘ e) = _
    rw [← Measure.map_map unitary_example_chart.continuous.measurable e.continuous.measurable,
      hdt,unitary_example_preserving.map_eq]
  have hc : Continuous (fun v : ℝ => (e.trans unitary_example_chart).symm (v,1)) :=
    (e.trans unitary_example_chart).symm.continuous.comp (continuous_id.prodMk continuous_const)
  rw [quotientSlice_eq dt _ C hm,unitary_example_slice e he hC,measureReal_def,
    Measure.map_apply hc.measurable MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
  change (volume : Measure ℝ).real (Icc (1/5) (1/4)) = _
  rw [Real.volume_real_Icc]
  norm_num

end Manin
