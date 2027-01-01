import Manin.HomHaarKernel
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Proposition 13.1, Step 4. Uniqueness of right Haar measure turns
right invariance of da × dk into an identity with the given right Haar
measure of the stabilizer. For fixed da and fixed right Haar measure
there is exactly one measure dk on the kernel of the logarithm. This is
the normalization which defines the mass of the kernel quotient.
No statement here assumes left invariance on the stabilizer. -/

namespace Manin
open MeasureTheory
open scoped ENNReal

/-- A nonzero sigma-finite measure has a set of positive finite mass. -/
theorem hom_haar_finite_set {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (hμ : μ ≠ 0) : ∃ S, μ S ≠ 0 ∧ μ S ≠ ∞ := by
  have h : μ (⋃ n, spanningSets μ n) ≠ 0 := by
    rw [iUnion_spanningSets]; exact Measure.measure_univ_ne_zero.mpr hμ
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null h
  exact ⟨_, hn.ne', (measure_spanningSets_lt_top μ n).ne⟩

/-- A nonzero sigma-finite first factor cancels from a product measure. -/
theorem hom_haar_prod_cancel {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) [SigmaFinite μ] (hμ : μ ≠ 0) {ν₁ ν₂ : Measure Z} [SFinite ν₁] [SFinite ν₂]
    (h : μ.prod ν₁ = μ.prod ν₂) : ν₁ = ν₂ := by
  obtain ⟨S, h0, h1⟩ := hom_haar_finite_set μ hμ
  ext B _
  have hB := congrArg (fun ρ => ρ (S ×ˢ B)) h
  simp only [Measure.prod_prod] at hB
  exact (ENNReal.mul_right_inj h0 h1).mp hB

/-- A scalar on the second factor of a product measure. -/
theorem hom_haar_prod_smul {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Z) [SFinite ν] (c : ℝ≥0∞) :
    μ.prod (c • ν) = c • μ.prod ν := by
  ext S hS
  rw [Measure.smul_apply, Measure.prod_apply hS, Measure.prod_apply hS, smul_eq_mul,
    ← lintegral_const_mul _ (measurable_measure_prodMk_left hS)]
  rfl

section Group
variable {H : Type*} [Group H] [MeasurableSpace H] [MeasurableMul₂ H] [MeasurableInv H]

/-- Right-invariant sigma-finite measures are proportional. -/
theorem hom_haar_right_unique (μ ν : Measure H) [SigmaFinite μ] [SigmaFinite ν]
    [μ.IsMulRightInvariant] [ν.IsMulRightInvariant] (hμ : μ ≠ 0) (hν : ν ≠ 0) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ μ = c • ν := by
  have hz : ∀ ρ : Measure H, ρ ≠ 0 → ρ.inv ≠ 0 := by
    intro ρ hρ h
    apply hρ
    rw [← ρ.inv_inv, h, Measure.inv, Measure.map_zero]
  obtain ⟨S, h0, h1⟩ := hom_haar_finite_set ν.inv (hz ν hν)
  have hc := measure_eq_div_smul μ.inv ν.inv h0 h1
  set c := μ.inv S / ν.inv S
  have hcμ : μ = c • ν := by
    have h := congrArg Measure.inv hc
    rwa [Measure.inv_inv, Measure.inv, Measure.map_smul, ← Measure.inv, Measure.inv_inv] at h
  refine ⟨c, ?_, ?_, hcμ⟩
  · intro h
    exact hμ (by rw [hcμ, h, zero_smul])
  · intro h
    obtain ⟨B, hB, hB'⟩ := hom_haar_finite_set μ hμ
    rw [hcμ, h, Measure.smul_apply, smul_eq_mul] at hB hB'
    exact hB' (ENNReal.top_mul (right_ne_zero_of_mul hB))

end Group

variable {H A : Type*} [Group H] [MeasurableSpace H] [MeasurableMul₂ H] [MeasurableInv H]
    [AddCommGroup A] [MeasurableSpace A] (L : H →* Multiplicative A)
    (hL : Measurable fun h => (L h).toAdd) {t : A → H} (ht : Measurable t)
    (hLt : ∀ r, (L (t r)).toAdd = r) (da : Measure A) [SigmaFinite da]

include hL ht hLt

theorem hom_haar_sigma_finite (muK : Measure L.ker) [SigmaFinite muK] :
    SigmaFinite (homHaarMeasure L da muK t) :=
  (homHaarEquiv L hL ht hLt).sigmaFinite_map

/-- The kernel measure is determined by its image and by da. -/
theorem hom_haar_kernel_unique (ha : da ≠ 0) {μ₁ μ₂ : Measure L.ker} [SFinite μ₁] [SFinite μ₂]
    (h : homHaarMeasure L da μ₁ t = homHaarMeasure L da μ₂ t) : μ₁ = μ₂ :=
  hom_haar_prod_cancel da ha ((homHaarEquiv L hL ht hLt).map_measurableEquiv_injective h)

/-- Step B2: every right Haar measure on the stabilizer is da × dk for
a positive finite multiple of a given right-invariant kernel measure. -/
theorem hom_haar_normalize [MeasurableAdd A] [da.IsAddRightInvariant] (ha : da ≠ 0)
    (muH : Measure H) [SigmaFinite muH] [muH.IsMulRightInvariant] (hH : muH ≠ 0)
    (muK : Measure L.ker) [SigmaFinite muK] [muK.IsMulRightInvariant] (hK : muK ≠ 0) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ muH = homHaarMeasure L da (c • muK) t := by
  haveI := hom_haar_sigma_finite L hL ht hLt da muK
  haveI := hom_haar_right_invariant L da muK hL ht hLt
  have h0 : homHaarMeasure L da muK t ≠ 0 := by
    intro h
    refine hK (hom_haar_kernel_unique L hL ht hLt da ha (μ₂ := 0) ?_)
    rw [h, homHaarMeasure, Measure.prod_zero, Measure.map_zero]
  obtain ⟨c, hc, hc', h⟩ := hom_haar_right_unique muH _ hH h0
  refine ⟨c, hc, hc', ?_⟩
  rw [h, homHaarMeasure, homHaarMeasure, hom_haar_prod_smul, Measure.map_smul]

/-- The kernel measure does not depend on the section of the logarithm. -/
theorem hom_haar_section (muK : Measure L.ker) [SFinite muK]
    [muK.IsMulRightInvariant] {t' : A → H} (ht' : Measurable t')
    (hLt' : ∀ r, (L (t' r)).toAdd = r) :
    homHaarMeasure L da muK t' = homHaarMeasure L da muK t := by
  have hc : ∀ r, t' r * (t r)⁻¹ ∈ L.ker := by
    intro r
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
    apply Multiplicative.toAdd.injective
    rw [hLt, hLt']
  have hm : Measurable fun x : A × L.ker => x.2.val * t x.1 :=
    (homHaarEquiv L hL ht hLt).measurable
  have hS : MeasurePreserving
      (fun x : A × L.ker => (x.1, x.2 * (⟨t' x.1 * (t x.1)⁻¹, hc x.1⟩ : L.ker)))
      (da.prod muK) (da.prod muK) := by
    refine (MeasurePreserving.id da).skew_product
      (g := fun r k => k * (⟨t' r * (t r)⁻¹, hc r⟩ : L.ker)) ?_
      (Filter.Eventually.of_forall fun r => ?_)
    · exact ((measurable_subtype_coe.comp measurable_snd).mul
        ((ht'.mul ht.inv).comp measurable_fst)).subtype_mk
    · exact map_mul_right_eq_self muK _
  unfold homHaarMeasure
  conv_rhs => rw [← hS.map_eq, Measure.map_map hm hS.measurable]
  congr 1
  funext x
  simp only [Function.comp_apply, Subgroup.coe_mul, mul_assoc, inv_mul_cancel, mul_one, id]

/-- Left translation by a kernel element preserves dk if it preserves
the right Haar measure of the stabilizer. -/
theorem hom_haar_kernel_left (ha : da ≠ 0) (muK : Measure L.ker) [SFinite muK] (k : L.ker)
    (h : (homHaarMeasure L da muK t).map (fun x => k.val * x) = homHaarMeasure L da muK t) :
    muK.map (fun x => k * x) = muK := by
  have hk : Measurable fun x : L.ker => k * x :=
    (measurable_subtype_coe.const_mul k.val).subtype_mk
  have hm : Measurable fun x : A × L.ker => x.2.val * t x.1 :=
    (homHaarEquiv L hL ht hLt).measurable
  refine hom_haar_kernel_unique L hL ht hLt da ha ?_
  conv_rhs => rw [← h]
  unfold homHaarMeasure
  rw [Measure.map_map (measurable_const_mul k.val) hm]
  have hp := Measure.map_prod_map da muK measurable_id hk
  rw [Measure.map_id] at hp
  rw [hp, Measure.map_map hm (measurable_id.prodMap hk)]
  congr 1
  funext x
  simp only [Function.comp_apply, Prod.map, id, Subgroup.coe_mul, mul_assoc]

end Manin
