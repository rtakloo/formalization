import Manin.UnitaryActualTorusQuotient
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.GroupTheory.Index
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-! §7, v1 lines 2450–2495. Local invariant form measures, the global product
and the measurable rational-point chart are geometric input. The canonical
measure and its decomposition use Liang, Oki, Yang and Yu, *On Tamagawa
numbers of CM tori*, Algebra & Number Theory 18 (2024), §2A, Definition 2.2,
(2-1), Remark 2.3 and Definition 2.4, pp. 589–591. The canonical mass uses
Ono's formula there, §2B, Theorem 2.5, (2-3) and Remark 2.6, p. 591.

The dimension of the torus controls the discriminant power. The rank of
the invariant character lattice controls the number of norm coordinates.
The two integers may differ. The scalar ρ is the positive leading
coefficient at one of the finite Artin L-function of the geometric
character lattice, with the pole removed using the invariant rank. -/

namespace Manin

open MeasureTheory NumberField Multiplicative Set
open scoped ENNReal

/-- Insert the finite Artin factor in the invariant form measure. The
archimedean factor is one. The form already uses self-dual coordinates. -/
noncomputable def unitaryTorusMultiplicative {L : Type*} [MeasurableSpace L]
    (factor : ℝ) (ω : Measure L) : Measure L :=
  ENNReal.ofReal factor • ω

theorem unitary_torus_multiplicative_haar {L : Type*} [Group L] [TopologicalSpace L]
    [MeasurableSpace L] (ω : Measure L) [ω.IsHaarMeasure] {factor : ℝ} (hf : 0 < factor) :
    (unitaryTorusMultiplicative factor ω).IsHaarMeasure :=
  Measure.IsHaarMeasure.smul ω (ENNReal.ofReal_pos.mpr hf).ne' ENNReal.ofReal_ne_top

/-- The finite list includes the support of the absolute different.
Its positive local norm factors multiply to the absolute discriminant.
Each of the d self-dual coordinates contributes the inverse square root. -/
theorem unitary_torus_discriminant (F : Type) [Field F] [NumberField F]
    (d : ℕ) {V : Type*} [Fintype V] (D : V → ℝ) (hD : ∀ v, 0 < D v)
    (hprod : ∏ v, D v = |(discr F : ℝ)|) :
    ∏ v, (Real.sqrt (D v))⁻¹ ^ d = (Real.sqrt |(discr F : ℝ)| ^ d)⁻¹ := by
  have hs : (∏ v, Real.sqrt (D v)) = Real.sqrt |(discr F : ℝ)| := by
    symm
    apply (Real.sqrt_eq_iff_mul_self_eq (abs_nonneg _)
      (Finset.prod_nonneg fun v _ ↦ Real.sqrt_nonneg _)).mpr
    symm
    rw [← Finset.prod_mul_distrib, ← hprod]
    exact Finset.prod_congr rfl fun v _ ↦ Real.mul_self_sqrt (hD v).le
  rw [Finset.prod_pow, Finset.prod_inv_distrib, hs, inv_pow]

variable {A G : Type*} [CommGroup A] [CommGroup G] [MeasurableSpace A]
    [MeasurableSpace G] [MeasurableSingletonClass G]

/-- A measurable lift of the principal quotient gives a chart whose first
coordinate runs through the rational points, with counting measure. -/
def UnitaryTorusCounting (d : G →* A) (e : G × (A ⧸ d.range) ≃ᵐ A)
    (ω : Measure A) (μ : Measure (A ⧸ d.range)) : Prop :=
  (∀ g q, e (g, q) = d g * e (1, q)) ∧
  (∀ q, QuotientGroup.mk (e (1, q)) = q) ∧
  ω.map e.symm = Measure.count.prod μ

/-- Both quotient measures use the same counting chart. The reference
product includes the finite Artin factors and uses the unscaled form
measures. Its self-dual rescaling and LOYY's extra residue divisor give
the two adelic measures. -/
theorem unitary_torus_counting_scale (F : Type) [Field F] [NumberField F]
    (n : ℕ) (d : G →* A) (e : G × (A ⧸ d.range) ≃ᵐ A)
    {ω₀ ω ω' : Measure A} {μ ν : Measure (A ⧸ d.range)} {ρ : ℝ}
    [SigmaFinite μ] [SigmaFinite ν]
    (hρ : 0 < ρ) (hω : ω = ENNReal.ofReal (Real.sqrt |(discr F : ℝ)| ^ n)⁻¹ • ω₀)
    (hω' : ω' = ENNReal.ofReal (Real.sqrt |(discr F : ℝ)| ^ n * ρ)⁻¹ • ω₀)
    (hμ : UnitaryTorusCounting d e ω μ) (hν : UnitaryTorusCounting d e ω' ν) :
    μ = ENNReal.ofReal ρ • ν := by
  have he : ω = ENNReal.ofReal ρ • ω' := by
    rw [hω, hω', smul_smul, ← ENNReal.ofReal_mul hρ.le, mul_inv_rev, ← mul_assoc,
      mul_inv_cancel₀ hρ.ne', one_mul]
  have h := hμ.2.2
  rw [he, Measure.map_smul, hν.2.2] at h
  ext s hs
  have hs' := congrArg (fun m : Measure (G × (A ⧸ d.range)) ↦ m ({1} ×ˢ s)) h.symm
  simpa only [Measure.smul_apply, smul_eq_mul, Measure.prod_prod, Measure.count_singleton,
    one_mul] using hs'

/-- The positive norm coordinate in LOYY (2-1), extended by zero. -/
noncomputable def unitaryTorusNormMeasure : Measure ℝ :=
  ((volume : Measure ℝ).withDensity fun t ↦ ENNReal.ofReal t⁻¹).restrict (Ioi 0)

private theorem norm_interval {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    unitaryTorusNormMeasure (Ioc a b) = ENNReal.ofReal (Real.log b - Real.log a) := by
  have hb := ha.trans_le hab
  have hi : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioc a b) volume := by
    have hc : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Icc a b) :=
      continuousOn_inv₀.mono fun _ ht ↦ (ha.trans_le ht.1).ne'
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he := integral_inv_of_pos ha hb
  rw [intervalIntegral.integral_of_le hab, Real.log_div hb.ne' ha.ne'] at he
  rw [unitaryTorusNormMeasure, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (show Ioc a b ⊆ Ioi 0 from fun _ ht ↦ ha.trans ht.1),
    withDensity_apply _ measurableSet_Ioc, ← he]
  symm
  apply ofReal_integral_eq_lintegral_ofReal hi
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact (inv_pos.mpr (ha.trans ht.1)).le

/-- Negative logarithm reverses the endpoints and preserves the normalized
one-dimensional measure. -/
theorem unitary_torus_norm_log :
    MeasurePreserving (fun t : ℝ ↦ -Real.log t) unitaryTorusNormMeasure volume := by
  have hm : Measurable (fun t : ℝ ↦ -Real.log t) := Real.measurable_log.neg
  refine ⟨hm, ?_⟩
  symm
  apply Measure.ext_of_Ico
  intro a b hab
  let f : ℝ → ℝ := fun t ↦ -Real.log t
  have he : (f ⁻¹' Ico a b) ∩ Ioi 0 = Ioc (Real.exp (-b)) (Real.exp (-a)) := by
    ext x
    change ((a ≤ -Real.log x ∧ -Real.log x < b) ∧ 0 < x) ↔ _
    constructor
    · rintro ⟨⟨h₁, h₂⟩, hx⟩
      exact ⟨(Real.lt_log_iff_exp_lt hx).mp (neg_lt.mp h₂),
        (Real.log_le_iff_le_exp hx).mp (le_neg.mp h₁)⟩
    · intro hx
      have hp := (Real.exp_pos _).trans hx.1
      exact ⟨⟨le_neg.mpr ((Real.log_le_iff_le_exp hp).mpr hx.2),
        neg_lt.mpr ((Real.lt_log_iff_exp_lt hp).mpr hx.1)⟩, hp⟩
  have hcut : unitaryTorusNormMeasure (f ⁻¹' Ico a b) =
      unitaryTorusNormMeasure (Ioc (Real.exp (-b)) (Real.exp (-a))) := by
    rw [unitaryTorusNormMeasure, Measure.restrict_apply (hm measurableSet_Ico), he,
      Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr (show Ioc (Real.exp (-b)) (Real.exp (-a)) ⊆ Ioi 0 from
        fun _ hx ↦ (Real.exp_pos _).trans hx.1)]
  rw [Measure.map_apply hm measurableSet_Ico, hcut,
    norm_interval (Real.exp_pos _) (Real.exp_le_exp.mpr (neg_le_neg hab.le)),
    Real.log_exp, Real.log_exp, Real.volume_Ico, neg_sub_neg]

variable {J : Type*} [Fintype J]

/-- The product includes the empty basis. -/
theorem unitary_torus_norm_logs :
    MeasurePreserving (fun x : J → ℝ ↦ fun j ↦ -Real.log (x j))
      (Measure.pi fun _ ↦ unitaryTorusNormMeasure) volume :=
  measurePreserving_pi (fun _ : J ↦ unitaryTorusNormMeasure) (fun _ ↦ volume)
    (f := fun _ t ↦ -Real.log t) fun _ ↦ unitary_torus_norm_log

theorem unitary_torus_zero_rank [IsEmpty J] :
    (volume : Measure (J → ℝ)) univ = 1 := by
  have h : (Icc (0 : J → ℝ) 1) = univ :=
    eq_univ_of_forall fun _ ↦ ⟨fun j ↦ isEmptyElim j, fun j ↦ isEmptyElim j⟩
  rw [← h, Real.volume_Icc_pi]
  simp

variable {Q : Type*} [CommGroup Q] [MeasurableSpace Q] [MeasurableMul₂ Q]
    [MeasurableInv Q] (L : Q →* Multiplicative (J → ℝ)) (σ : (J → ℝ) → Q)

/-- The kernel component for the chosen section of the class logarithm. -/
noncomputable def unitaryTorusKernelPart (hσ : ∀ u, L (σ u) = ofAdd u) (x : Q) :
    L.ker :=
  ⟨x / σ (L x).toAdd, by
    change L _ = 1
    rw [map_div, hσ, ofAdd_toAdd, div_self']⟩

/-- The section identifies the class group with the norm-one kernel times
the real logarithmic coordinates. -/
noncomputable def unitaryTorusMeasureChart (hσ : ∀ u, L (σ u) = ofAdd u)
    (hL : Measurable fun x ↦ (L x).toAdd) (hm : Measurable σ) :
    Q ≃ᵐ L.ker × (J → ℝ) where
  toFun x := (unitaryTorusKernelPart L σ hσ x, (L x).toAdd)
  invFun p := p.1.val * σ p.2
  left_inv x := div_mul_cancel _ _
  right_inv p := by
    have he : (L (p.1.val * σ p.2)).toAdd = p.2 := by
      rw [map_mul, show L p.1.val = 1 from p.1.property, one_mul, hσ, toAdd_ofAdd]
    apply Prod.ext
    · apply Subtype.ext
      change p.1.val * σ p.2 / σ (L (p.1.val * σ p.2)).toAdd = p.1.val
      rw [he, mul_div_cancel_right]
    · exact he
  measurable_toFun := ((measurable_id.div (hm.comp hL)).subtype_mk).prodMk hL
  measurable_invFun := (measurable_subtype_coe.comp measurable_fst).mul (hm.comp measurable_snd)

/-- LOYY's canonical disintegration in the positive norm coordinates.
The source measure is on the same quotient by counting measure. -/
def UnitaryTorusCanonical (hσ : ∀ u, L (σ u) = ofAdd u) (ν : Measure Q)
    (τ : Measure L.ker) : Prop :=
  ν.map (fun x ↦ (unitaryTorusKernelPart L σ hσ x,
    fun j ↦ Real.exp (-((L x).toAdd j)))) =
    τ.prod (Measure.pi fun _ ↦ unitaryTorusNormMeasure)

/-- Translate the canonical product to the manuscript's logarithmic
coordinates. The normalization on the kernel is multiplied by ρ. -/
theorem unitary_torus_disintegration (hσ : ∀ u, L (σ u) = ofAdd u)
    (hL : Measurable fun x ↦ (L x).toAdd) (hm : Measurable σ)
    {μ ν : Measure Q} {τ : Measure L.ker} [IsFiniteMeasure τ] {ρ : ℝ}
    (hμ : μ = ENNReal.ofReal ρ • ν) (hν : UnitaryTorusCanonical L σ hσ ν τ) :
    ((ENNReal.ofReal ρ • τ).prod volume).map
      (unitaryTorusMeasureChart L σ hσ hL hm).symm = μ := by
  let f : (J → ℝ) → (J → ℝ) := fun u j ↦ -Real.log (u j)
  let g : Q → L.ker × (J → ℝ) := fun x ↦
    (unitaryTorusKernelPart L σ hσ x, fun j ↦ Real.exp (-((L x).toAdd j)))
  have hg : Measurable g :=
    ((measurable_id.div (hm.comp hL)).subtype_mk).prodMk
      (measurable_pi_iff.mpr fun j ↦ ((measurable_pi_apply j).comp hL).neg.exp)
  have hf : MeasurePreserving f (Measure.pi fun _ ↦ unitaryTorusNormMeasure) volume :=
    unitary_torus_norm_logs
  haveI := hf.sigmaFinite
  have he : Prod.map id f ∘ g = ⇑(unitaryTorusMeasureChart L σ hσ hL hm) := by
    funext x
    apply Prod.ext
    · rfl
    · change (fun j ↦ -Real.log (Real.exp (-((L x).toAdd j)))) = (L x).toAdd
      simp [Real.log_exp]
  have ht : ν.map (unitaryTorusMeasureChart L σ hσ hL hm) = τ.prod volume := by
    rw [← he, ← Measure.map_map (measurable_id.prodMap hf.measurable) hg,
      show ν.map g = _ from hν, ← Measure.map_prod_map _ _ measurable_id hf.measurable,
      Measure.map_id, hf.map_eq]
  have hp : (ENNReal.ofReal ρ • τ).prod (volume : Measure (J → ℝ)) =
      ENNReal.ofReal ρ • τ.prod volume := by
    ext s hs
    rw [Measure.prod_apply hs, Measure.smul_apply, Measure.prod_apply hs,
      lintegral_smul_measure]
  rw [hp, ← ht, Measure.map_smul, MeasurableEquiv.map_symm_map, hμ]

/-- Ono's theorem uses the first cohomology of the geometric character
lattice and the kernel of localization in first cohomology of the torus.
The application must identify these finite groups with the supplied types. -/
def UnitaryTorusOno (τ : Measure L.ker) [IsFiniteMeasure τ] (H S : Type*) : Prop :=
  τ.real univ = (Nat.card H : ℝ) / Nat.card S

/-- Count the quotient of the Picard lattice by the boundary lattice
using the supplied identification with the first cohomology group. -/
theorem unitary_torus_measure_index {P : Type*} [AddCommGroup P] (Λ : AddSubgroup P)
    {H : Type*} [Finite H] [Nonempty H] (e : (P ⧸ Λ) ≃ H) :
    0 < Λ.index ∧ Λ.index = Nat.card H := by
  have h : Λ.index = Nat.card H := Nat.card_congr e
  exact ⟨h.symm ▸ Nat.card_pos, h⟩

omit [Fintype J] [MeasurableMul₂ Q] [MeasurableInv Q] in
/-- The finite-index comparison is an independent geometric input. The
cohomological numerator is the boundary index and the denominator is
the order of the localization kernel, including all places. -/
theorem unitary_torus_ono_mass {τ : Measure L.ker} [IsFiniteMeasure τ] {H S : Type*}
    [Finite H] [Nonempty H] [Finite S] [Nonempty S]
    {iT sT : ℕ} (hi : iT = Nat.card H) (hs : sT = Nat.card S)
    {ρ : ℝ} (hρ : 0 < ρ) (hOno : UnitaryTorusOno L τ H S) :
    0 < (ENNReal.ofReal ρ • τ).real univ ∧
      (ENNReal.ofReal ρ • τ).real univ = ρ * (iT : ℝ) / sT := by
  rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hρ.le,
    show τ.real univ = _ from hOno, hi, hs,
    ← mul_div_assoc]
  exact ⟨div_pos (mul_pos hρ (Nat.cast_pos.mpr Nat.card_pos))
    (Nat.cast_pos.mpr Nat.card_pos), rfl⟩

variable {F : Type} [Field F] [NumberField F] [TopologicalSpace A]
    {M : Type*} [AddCommGroup M] (ev : M → A →ₜ* NarrowIdele F)
    (b : Basis J ℤ M) (d : G →* A) (r : M → G →* Fˣ)
    (hd : ∀ m x, ev m (d x) = narrowDiagonal F (r m x))

/-- The section obtained from the real right inverse to the cocharacter pairing. -/
noncomputable def unitaryTorusMeasureSection {I : Type*} [Fintype I]
    (c : I → Multiplicative ℝ →ₜ* A) (R : (J → ℝ) →ₗ[ℝ] (I → ℝ)) (u : J → ℝ) :
    A ⧸ d.range :=
  QuotientGroup.mk (∏ i, c i (ofAdd (R u i)))

omit [MeasurableSpace A] [MeasurableSpace G] [MeasurableSingletonClass G] [Fintype J] in
theorem unitary_torus_measure_section {I : Type*} [Fintype I]
    (c : I → Multiplicative ℝ →ₜ* A) (k : I → M →+ ℤ)
    (hc : ∀ i m t, ev m (c i (ofAdd t)) =
      unitaryArch F (-t / (Module.finrank ℚ F : ℝ)) ^ (k i m))
    (R : (J → ℝ) →ₗ[ℝ] (I → ℝ))
    (hR : ∀ u j, ∑ i, R u i * (k i (b j) : ℝ) = u j) (u : J → ℝ) :
    unitaryTorusClassLog ev b d r hd (unitaryTorusMeasureSection d c R u) = ofAdd u := by
  apply toAdd.injective
  funext j
  rw [unitaryTorusMeasureSection, unitary_torus_class_log_mk, map_prod, toAdd_prod,
    Finset.sum_apply, toAdd_ofAdd, ← hR u j]
  exact Finset.sum_congr rfl fun i _ ↦ unitary_torus_arch_pair ev c k hc i (b j) _

/-- Lemma 7.1 on the supplied arithmetic quotient. The two adelic
normalizations and common counting chart are geometric input. LOYY's
positive-coordinate decomposition and Ono's formula are separate premises. -/
theorem unitary_torus_measure
    [MeasurableMul₂ (A ⧸ d.range)] [MeasurableInv (A ⧸ d.range)]
    (n : ℕ) (e : G × (A ⧸ d.range) ≃ᵐ A)
    {ω₀ ω ω' : Measure A} {μ ν : Measure (A ⧸ d.range)} {ρ : ℝ}
    [SigmaFinite μ] [SigmaFinite ν]
    (hρ : 0 < ρ) (hω : ω = ENNReal.ofReal (Real.sqrt |(discr F : ℝ)| ^ n)⁻¹ • ω₀)
    (hω' : ω' = ENNReal.ofReal (Real.sqrt |(discr F : ℝ)| ^ n * ρ)⁻¹ • ω₀)
    (hμ : UnitaryTorusCounting d e ω μ) (hν : UnitaryTorusCounting d e ω' ν)
    (hcomp : UnitaryTorusLOYY (UnitaryTorusNormOne ev b) d)
    (σ : (J → ℝ) → A ⧸ d.range)
    (hσ : ∀ u, unitaryTorusClassLog ev b d r hd (σ u) = ofAdd u)
    (hL : Measurable fun x ↦ (unitaryTorusClassLog ev b d r hd x).toAdd)
    (hm : Measurable σ)
    {τ : Measure (unitaryTorusClassLog ev b d r hd).toMonoidHom.ker} [IsFiniteMeasure τ]
    (hcan : UnitaryTorusCanonical (unitaryTorusClassLog ev b d r hd).toMonoidHom σ hσ ν τ)
    {H S : Type*} [Finite H] [Nonempty H] [Finite S] [Nonempty S]
    {P : Type*} [AddCommGroup P] (Λ : AddSubgroup P) (hindex : (P ⧸ Λ) ≃ H)
    {sT : ℕ} (hs : sT = Nat.card S)
    (hOno : UnitaryTorusOno (unitaryTorusClassLog ev b d r hd).toMonoidHom τ H S) :
    CompactSpace (unitaryTorusClassLog ev b d r hd).toMonoidHom.ker ∧
      ∃ dc : Measure (unitaryTorusClassLog ev b d r hd).toMonoidHom.ker,
        IsFiniteMeasure dc ∧ 0 < dc.real univ ∧ dc.real univ = ρ * (Λ.index : ℝ) / sT ∧
        (dc.prod volume).map (unitaryTorusMeasureChart
          (unitaryTorusClassLog ev b d r hd).toMonoidHom σ hσ hL hm).symm = μ := by
  have hscale := unitary_torus_counting_scale F n d e hρ hω hω' hμ hν
  have hmass := unitary_torus_ono_mass _ (unitary_torus_measure_index Λ hindex).2 hs hρ hOno
  refine ⟨unitary_torus_kernel_compact ev b d r hd hcomp, ENNReal.ofReal ρ • τ,
    ⟨(ENNReal.toReal_pos_iff.mp hmass.1).2⟩, hmass.1, hmass.2, ?_⟩
  exact unitary_torus_disintegration _ σ hσ hL hm hscale hcan

end Manin
