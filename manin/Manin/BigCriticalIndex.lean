import Manin.BigProjection
import Manin.RowContacts
import Manin.CellVariation
import Manin.VolumeBound
import Mathlib.MeasureTheory.Constructions.Pi

/-! §11. Numbering the critical components for the orthant calculation.
The change of indices preserves the local first-contact estimate, ball
bounds and the translated integral limit, with no change of measure. -/

namespace Manin
open MeasureTheory Filter Topology Set

section Reindex

variable {I I' : Type*} [Fintype I] [Fintype I'] (e : I' ≃ I)

theorem big_index_volume :
    MeasurePreserving (fun x : I → ℝ => fun j => x (e j)) volume volume :=
  MeasurePreserving.symm (MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) e)
    (volume_measurePreserving_piCongrLeft (fun _ : I => ℝ) e)

theorem big_index_integral (ψ : (I' → ℝ) → ℂ) :
    (∫ x : I → ℝ, ψ (fun j => x (e j))) = ∫ x, ψ x :=
  (MeasurePreserving.symm (MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) e)
    (volume_measurePreserving_piCongrLeft (fun _ : I => ℝ) e)).integral_comp' ψ

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {w : Y → I → ℝ}
    {φ : Y → ℂ} {A : ℂ}

theorem big_index_boxes (hb : VolumeBoxBound ν w) :
    VolumeBoxBound ν (fun y j => w y (e j)) := by
  intro r
  obtain ⟨M,hM,hb'⟩ := hb r
  refine ⟨M,hM,fun z => le_trans (measure_mono ?_) (hb' (fun i => z (e.symm i)))⟩
  intro y hy
  simp only [mem_preimage,Metric.mem_closedBall,dist_eq_norm] at hy ⊢
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hy)).mpr fun i => ?_
  have hi := (norm_le_pi_norm ((fun j => w y (e j)) - z) (e.symm i)).trans hy
  simpa only [Pi.sub_apply,Equiv.apply_symm_apply] using hi

theorem big_index_translated
    (ht : ∀ ψ : (I → ℝ) → ℂ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun z => ∫ y, φ y * ψ (w y - z) ∂ν) atTop (𝓝 (A * ∫ x, ψ x))) :
    ∀ ψ : (I' → ℝ) → ℂ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun z => ∫ y, φ y * ψ ((fun j => w y (e j)) - z) ∂ν)
        atTop (𝓝 (A * ∫ x, ψ x)) := by
  intro ψ hp hk
  let E := fun x : I → ℝ => fun j => x (e j)
  let D := fun z : I' → ℝ => fun i => z (e.symm i)
  have hc : Continuous E := continuous_pi fun j => continuous_apply (e j)
  have hd : Continuous D := continuous_pi fun i => continuous_apply (e.symm i)
  have hs : HasCompactSupport (fun x => ψ (E x)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((show IsCompact (tsupport ψ) from hk).image hd) ?_
    intro x hx
    exact ⟨E x,subset_closure (show E x ∈ Function.support ψ from hx),
      funext fun i => congrArg x (e.apply_symm_apply i)⟩
  have hD : Tendsto D atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (E b)] with z hz i
    simpa only [E,D,Equiv.apply_symm_apply] using hz (e.symm i)
  have hl := (ht (fun x => ψ (E x)) (hp.comp hc) hs).comp hD
  have hi : (∫ x, ψ (E x)) = ∫ x, ψ x := big_index_integral e ψ
  rw [hi] at hl
  refine hl.congr' (Eventually.of_forall fun z => ?_)
  have he (y : Y) : E (w y - D z) = (fun j => w y (e j)) - z := by
    funext j
    simp only [E,D,Pi.sub_apply,Equiv.symm_apply_apply]
  simp only [Function.comp_apply,he]

variable [DecidableEq I] [DecidableEq I']
    {X : ℕ → Type} [∀ v, MeasurableSpace (X v)]
    {μ : ∀ v, Measure (X v)} {u : ∀ v, X v → I → ℝ} {χ : ∀ v, X v → ℂ}
    {q : ℕ → ℝ} {r : I → PrimeRow} {ε : ℝ}

theorem big_index_contact (q : ℕ → ℝ) (r : I → PrimeRow) (v : ℕ)
    {s : Set (I' → ℝ)} (hs : MeasurableSet s) :
    firstContact q (fun j => r (e j)) v s =
      firstContact q r v ((fun x : I → ℝ => fun j => x (e j)) ⁻¹' s) := by
  let E := fun x : I → ℝ => fun j => x (e j)
  have hm : MeasurableSet (E ⁻¹' s) := (big_index_volume e).measurable hs
  have hi (a : ℂ) (x : I → ℝ) :
      s.indicator (fun _ => a) (E x) = (E ⁻¹' s).indicator (fun _ => a) x := by
    by_cases h : E x ∈ s
    · rw [indicator_of_mem h, indicator_of_mem (show x ∈ E ⁻¹' s from h)]
    · rw [indicator_of_not_mem h, indicator_of_not_mem (show x ∉ E ⁻¹' s from h)]
  rw [firstContact,firstContact,VectorMeasure.add_apply,VectorMeasure.add_apply,
    atomMeasure_apply _ _ hs,atomMeasure_apply _ _ hm,
    complexMeasure_sum_apply,complexMeasure_sum_apply]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact hi 1 0
  · rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [complexMeasure_sum_apply,complexMeasure_sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : (r (e j)).degree v x = 1
    · have he : E (Pi.single (e j) (Real.log (q v))) = Pi.single j (Real.log (q v)) := by
        funext i
        dsimp only [E]
        by_cases hi : i = j
        · subst i
          rw [Pi.single_eq_same,Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne (e.injective.ne hi),Pi.single_eq_of_ne hi]
      rw [if_pos h,if_pos h,atomMeasure_apply _ _ hs,atomMeasure_apply _ _ hm,← he]
      exact hi _ _
    · simp only [if_neg h,VectorMeasure.zero_apply]

/-- Pull disjoint measurable families back to the old coordinates. The
same numerical error function works, also for complex local phases. -/
theorem big_local_estimate_reindex (hu : ∀ v, Measurable (u v))
    (he : LocalEstimate q ε r μ u χ) :
    LocalEstimate q ε (fun j => r (e j)) μ (fun v x j => u v x (e j)) χ := by
  obtain ⟨δ,hδ,ho⟩ := he
  refine ⟨δ,?_,ho⟩
  intro v n s hs hd
  let E := fun x : I → ℝ => fun j => x (e j)
  have hm : Measurable E := (big_index_volume e).measurable
  have h := hδ v n (fun i => E ⁻¹' s i) (fun i => hm (hs i))
    (fun _ _ hij => (hd hij).preimage E)
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun i _ => ?_
  have heq : boxMeasure (μ v) (fun x j => u v x (e j)) (χ v) (s i) =
      boxMeasure (μ v) (u v) (χ v) (E ⁻¹' s i) := by
    have hl : Measurable (fun x j => u v x (e j)) := hm.comp (hu v)
    rw [boxMeasure,boxMeasure,VectorMeasure.map_apply _ hl (hs i),
      VectorMeasure.map_apply _ (hu v) (hm (hs i))]
    rfl
  rw [VectorMeasure.sub_apply,VectorMeasure.sub_apply,big_index_contact e q r v (hs i),heq]

end Reindex

variable {J : Type*} [Fintype J] [Nonempty J] (ℓ κ : J → ℝ)

noncomputable def bigCriticalIndex (hℓ : ∀ j, 0 < ℓ j) :
    Fin (bigB ℓ κ - 1 + 1) ≃ ↥(bigCritical ℓ κ) :=
  (Fintype.equivFinOfCardEq (show Fintype.card ↥(bigCritical ℓ κ) = bigB ℓ κ - 1 + 1 by
    rw [Fintype.card_coe]
    exact (Nat.sub_add_cancel (bigB_pos κ hℓ)).symm)).symm

theorem big_index_height (hℓ : ∀ j, 0 < ℓ j) (x : J → ℝ) :
    (∑ j, ℓ (bigCriticalIndex ℓ κ hℓ j).val *
      bigHeightProjection ℓ κ x (bigCriticalIndex ℓ κ hℓ j)) = ∑ i, ℓ i * x i :=
  ((bigCriticalIndex ℓ κ hℓ).sum_comp
    (fun j => ℓ j.val * bigHeightProjection ℓ κ x j)).trans (big_projection_height κ hℓ x)

theorem big_index_product (hℓ : ∀ j, 0 < ℓ j) {M : Type*} [CommMonoid M] (f : J → M) :
    (∏ j, f (bigCriticalIndex ℓ κ hℓ j).val) = ∏ i ∈ bigCritical ℓ κ, f i :=
  ((bigCriticalIndex ℓ κ hℓ).prod_comp (fun j => f j.val)).trans
    (Finset.prod_subtype (p := fun j => j ∈ bigCritical ℓ κ) (bigCritical ℓ κ)
      (fun _ => Iff.rfl) f).symm

end Manin
