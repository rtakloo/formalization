import Manin.HomHaarOrbit
import Manin.HomPeriod

/-! Equation (13.3). The period may be computed on a fundamental domain
for left multiplication by Γ on the logarithm kernel. It agrees with the
integral over the quotient Γ\K and does not depend on the lift. Here the
kernel measure is also assumed left invariant under Γ. That follows when
left translation by the kernel preserves the right Haar measure of the
stabilizer, by hom_haar_kernel_left. -/

namespace Manin
open MeasureTheory Function
open scoped ENNReal

theorem hom_haar_measurable_mul {H : Type*} [Group H] [MeasurableSpace H] [MeasurableMul₂ H]
    (K : Subgroup H) : MeasurableMul₂ K :=
  ⟨((measurable_subtype_coe.comp measurable_fst).mul
    (measurable_subtype_coe.comp measurable_snd)).subtype_mk⟩

section Kernel
variable {K : Type*} [Group K] [MeasurableSpace K] [MeasurableMul₂ K]
    (μ : Measure K) (Γ : Subgroup K)
    (hl : ∀ γ ∈ Γ, μ.map (fun k => γ * k) = μ) {D : Set K} (hD : IsFundamentalDomain Γ D μ)

include hl in
theorem hom_haar_smul_invariant : SMulInvariantMeasure Γ K μ := by
  refine ⟨fun γ S hS => ?_⟩
  change μ ((fun k => γ.val * k) ⁻¹' S) = μ S
  rw [← Measure.map_apply (measurable_const_mul γ.val) hS, hl γ.val γ.property]

variable [μ.IsMulRightInvariant]

include hD in
/-- A right translate of a fundamental domain is a fundamental domain. -/
theorem hom_haar_domain_right (k₀ : K) :
    IsFundamentalDomain Γ ((fun k => k * k₀⁻¹) ⁻¹' D) μ :=
  hD.preimage_of_equiv (measurePreserving_mul_right μ k₀⁻¹).quasiMeasurePreserving
    (e := id) bijective_id fun γ k => mul_assoc γ.val k k₀⁻¹

variable [Countable Γ]

include hl hD in
/-- Right translation does not change integrals of Γ-invariant functions. -/
theorem hom_haar_domain_lintegral (k₀ : K) {f : K → ℝ≥0∞}
    (hf : ∀ γ ∈ Γ, ∀ k, f (γ * k) = f k) :
    ∫⁻ k in D, f (k * k₀) ∂μ = ∫⁻ k in D, f k ∂μ := by
  haveI := hom_haar_smul_invariant μ Γ hl
  have h := (measurePreserving_mul_right μ k₀).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.mulRight k₀).measurableEmbedding f ((fun k => k * k₀⁻¹) ⁻¹' D)
  have hs : (fun k => k * k₀) ⁻¹' ((fun k => k * k₀⁻¹) ⁻¹' D) = D := by
    ext k
    simp only [Set.mem_preimage, mul_inv_cancel_right]
  rw [hs] at h
  rw [h]
  exact (hom_haar_domain_right μ Γ hD k₀).setLIntegral_eq hD f fun γ k => hf γ.val γ.property k

include hl hD in
theorem hom_haar_domain_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k₀ : K)
    {f : K → E} (hf : ∀ γ ∈ Γ, ∀ k, f (γ * k) = f k) :
    ∫ k in D, f (k * k₀) ∂μ = ∫ k in D, f k ∂μ := by
  haveI := hom_haar_smul_invariant μ Γ hl
  have h := (measurePreserving_mul_right μ k₀).setIntegral_preimage_emb
    (MeasurableEquiv.mulRight k₀).measurableEmbedding f ((fun k => k * k₀⁻¹) ⁻¹' D)
  have hs : (fun k => k * k₀) ⁻¹' ((fun k => k * k₀⁻¹) ⁻¹' D) = D := by
    ext k
    simp only [Set.mem_preimage, mul_inv_cancel_right]
  rw [hs] at h
  rw [h]
  exact (hom_haar_domain_right μ Γ hD k₀).setIntegral_eq hD fun γ k => hf γ.val γ.property k

end Kernel

variable {G H Y A : Type*} [Group G] [Group H] [AddCommGroup A] (ι : H →* G)
    (L : H →* Multiplicative A) [MeasurableSpace H] [MeasurableMul₂ H]
    {y : G → Y} {a : G → A} (hy : ∀ g g', y g' = y g ↔ ∃ h, ι h * g = g')
    (hs : ∀ h g, a (ι h * g) = a g - (L h).toAdd)
    (muK : Measure L.ker) [muK.IsMulRightInvariant] (Γ : Subgroup L.ker) [Countable Γ]
    (hl : ∀ γ ∈ Γ, muK.map (fun k => γ * k) = muK)
    {D : Set L.ker} (hD : IsFundamentalDomain Γ D muK)

/-- Normalized restriction of the kernel measure to D. -/
noncomputable def homHaarLaw {L : H →* Multiplicative A} (muK : Measure L.ker)
    (D : Set L.ker) : Measure L.ker :=
  (muK D)⁻¹ • muK.restrict D

include hy hs hl hD

/-- The nonnegative period over D is the same for all lifts of (y,a). -/
theorem hom_haar_lperiod_lift {Ψ : G → ℝ≥0∞} (hΨ : ∀ γ ∈ Γ, ∀ g, Ψ (ι γ.val * g) = Ψ g)
    {g g' : G} (hg : y g' = y g) (ha : a g' = a g) :
    homLPeriod ι L (homHaarLaw muK D) id Ψ g' = homLPeriod ι L (homHaarLaw muK D) id Ψ g := by
  haveI := hom_haar_measurable_mul L.ker
  obtain ⟨k₀, hk⟩ := (hom_fiber_iff ι L hy hs g g').mp ⟨hg, ha⟩
  unfold homLPeriod homHaarLaw
  rw [lintegral_smul_measure, lintegral_smul_measure]
  congr 1
  have h := hom_haar_domain_lintegral muK Γ hl hD k₀ (f := fun k => Ψ (ι k.val * g)) ?_
  · refine Eq.trans (lintegral_congr fun k => ?_) h
    change Ψ (ι k.val * g') = Ψ (ι (k.val * k₀.val) * g)
    rw [← hk, ← mul_assoc, ← map_mul]
  · intro γ hγ k
    change Ψ (ι (γ.val * k.val) * g) = Ψ (ι k.val * g)
    rw [map_mul, mul_assoc, hΨ γ hγ]

/-- The period with values in a normed space is the same for all lifts. -/
theorem hom_haar_period_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ψ : G → E}
    (hΨ : ∀ γ ∈ Γ, ∀ g, Ψ (ι γ.val * g) = Ψ g)
    {g g' : G} (hg : y g' = y g) (ha : a g' = a g) :
    ∫ k, Ψ (ι k.val * g') ∂homHaarLaw muK D = ∫ k, Ψ (ι k.val * g) ∂homHaarLaw muK D := by
  haveI := hom_haar_measurable_mul L.ker
  obtain ⟨k₀, hk⟩ := (hom_fiber_iff ι L hy hs g g').mp ⟨hg, ha⟩
  unfold homHaarLaw
  rw [integral_smul_measure, integral_smul_measure]
  congr 1
  have h := hom_haar_domain_integral muK Γ hl hD k₀ (f := fun k => Ψ (ι k.val * g)) ?_
  · rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    change Ψ (ι k.val * g') = Ψ (ι (k.val * k₀.val) * g)
    rw [← hk, ← mul_assoc, ← map_mul]
  · intro γ hγ k
    change Ψ (ι (γ.val * k.val) * g) = Ψ (ι k.val * g)
    rw [map_mul, mul_assoc, hΨ γ hγ]

omit [MeasurableMul₂ H] [muK.IsMulRightInvariant] [Countable Γ] hy hs hl hD

/-- The period over D is the integral over the quotient Γ\K, for the
image law and for any choice of coset representatives. -/
theorem hom_haar_lperiod_quotient {Ψ : G → ℝ≥0∞}
    (hΨ : ∀ γ ∈ Γ, ∀ g, Ψ (ι γ.val * g) = Ψ g)
    {s : Quotient (QuotientGroup.rightRel Γ) → L.ker}
    (hsec : RightInverse s (Quotient.mk (QuotientGroup.rightRel Γ))) {g : G}
    (hm : Measurable fun k : L.ker => Ψ (ι k.val * g)) :
    homLPeriod ι L ((homHaarLaw muK D).map (Quotient.mk (QuotientGroup.rightRel Γ))) s Ψ g =
      homLPeriod ι L (homHaarLaw muK D) id Ψ g := by
  have hq : Measurable (Quotient.mk (QuotientGroup.rightRel Γ)) :=
    measurable_quotient_mk''
  have he : ∀ k : L.ker, Ψ (ι (s (Quotient.mk _ k)).val * g) = Ψ (ι k.val * g) := fun k =>
    hom_period_coset ι L Γ Ψ hΨ _ _ (hsec (Quotient.mk _ k)) g
  have hf : Measurable fun q => Ψ (ι (s q).val * g) := by
    exact measurable_from_quotient.mpr ((congrArg Measurable (funext he)).mpr hm)
  unfold homLPeriod
  rw [lintegral_map hf hq]
  exact lintegral_congr he

end Manin
