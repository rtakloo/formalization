import Manin.DegreeOneIdeals
import Manin.HomQhnResidueFromVoight
import Mathlib.NumberTheory.NumberField.Units.Regulator

/-! Voight's analytic class number formula and the §13 split-quadric residue.

The only literature premise is the continuation and complex limit in
Theorem 26.2.3. All constants in it are arithmetic invariants of the field.
The Euler product, positivity and removal of the singularity are deductions. -/

namespace Manin

open NumberField NumberField.InfinitePlace Filter Topology IsDedekindDomain
open scoped Classical nonZeroDivisors NNReal

section Formula

variable (F : Type*) [Field F] [NumberField F]

/-- Voight (26.2.4), with one place per conjugate pair and ordinary class group. -/
noncomputable def homQnrCoefficient : ℝ :=
  2 ^ nrRealPlaces F * (2 * Real.pi) ^ nrComplexPlaces F /
    (((NumberField.Units.torsionOrder F : ℕ) : ℝ) * Real.sqrt |(discr F : ℝ)|) *
    (classNumber F : ℝ) * NumberField.Units.regulator F

theorem hom_qnr_positive : 0 < homQnrCoefficient F := by
  have hw : 0 < (NumberField.Units.torsionOrder F : ℕ) :=
    (NumberField.Units.torsionOrder F).property
  have hd : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have hc : 0 < classNumber F := Fintype.card_pos
  have hr := NumberField.Units.regulator_pos F
  unfold homQnrCoefficient
  positivity

/-- The quotient index in §26.2 is a positive integer for each summand. -/
theorem hom_qnr_norm (I : (Ideal (𝓞 F))⁰) :
    Nat.card (𝓞 F ⧸ I.val) = Ideal.absNorm I.val ∧ 0 < Ideal.absNorm I.val :=
  ⟨by rw [Ideal.absNorm_apply, Submodule.cardQuot_apply],
    Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors I)⟩

/-- The field-specific literature input. The value assigned to Z at 1 is immaterial.
Absolute summability, positivity and the Euler-product limit are proved separately. -/
def HomQnrVoight2623 : Prop :=
  ∃ Z : ℂ → ℂ,
    DifferentiableOn ℂ Z ({s : ℂ | 0 < s.re} \ {1}) ∧
    (∀ s : ℂ, 1 < s.re →
      Z s = ∑' I : (Ideal (𝓞 F))⁰, (Nat.card (𝓞 F ⧸ I.val) : ℂ) ^ (-s)) ∧
    Tendsto (fun s : ℂ => (s - 1) * Z s) (𝓝[≠] 1) (𝓝 (homQnrCoefficient F : ℂ))

theorem hom_qnr_series {s : ℂ} (hs : 1 < s.re) :
    Summable (fun I : (Ideal (𝓞 F))⁰ => ‖(Nat.card (𝓞 F ⧸ I.val) : ℂ) ^ (-s)‖) ∧
    (∑' I : (Ideal (𝓞 F))⁰, (Nat.card (𝓞 F ⧸ I.val) : ℂ) ^ (-s)) =
      ∑' I : (Ideal (𝓞 F))⁰, 1 / (Ideal.absNorm I.val : ℂ) ^ s := by
  simp only [(hom_qnr_norm F _).1, Complex.cpow_neg, one_div]
  simpa only [one_div, and_true] using hom_qhn_voight_summable F hs

/-- Remove the simple pole, including differentiability at 1. -/
theorem hom_qnr_regularize (h : HomQnrVoight2623 F) :
    ∃ H : ℂ → ℂ, H 1 = (homQnrCoefficient F : ℂ) ∧
      DifferentiableOn ℂ H {s | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re →
        H s = (s - 1) * ∑' I : (Ideal (𝓞 F))⁰, 1 / (Ideal.absNorm I.val : ℂ) ^ s := by
  obtain ⟨Z, hd, he, ht⟩ := h
  refine ⟨Function.update (fun s : ℂ => (s - 1) * Z s) 1 (homQnrCoefficient F : ℂ),
    Function.update_self .., ?_, ?_⟩
  · have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have h1 : {s : ℂ | 0 < s.re} ∈ 𝓝 (1 : ℂ) := ho.mem_nhds (by simp)
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff h1).mp
      ⟨?_, continuousAt_update_same.mpr ht⟩
    refine ((differentiableOn_id.sub_const 1).mul hd).congr ?_
    exact fun s hs => Function.update_of_ne (show s ≠ 1 from hs.2) _ _
  · intro s hs
    have hne : s ≠ 1 := by rintro rfl; simp at hs
    rw [Function.update_of_ne hne, he s hs, (hom_qnr_series F hs).2]

/-- The real right limit for any field universe, via #72's product identity. -/
theorem hom_qnr_limit (h : HomQnrVoight2623 F) :
    Tendsto (fun s : ℝ => (s - 1) * ∏' w : HeightOneSpectrum (𝓞 F),
      (1 - (homQhnNorm F w : ℝ) ^ (-s))⁻¹) (𝓝[>] 1) (𝓝 (homQnrCoefficient F)) := by
  obtain ⟨Z, _, he, ht⟩ := h
  have hc : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.tendsto' 1 1
      Complex.ofReal_one).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    exact show (s : ℂ) ≠ 1 by exact_mod_cast hs.ne'
  apply tendsto_ofReal_iff.mp
  refine (ht.comp hc).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  have hs' : 1 < (s : ℂ).re := by simpa using hs
  rw [Function.comp_apply, he s hs', (hom_qnr_series F hs').2, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_one, (hom_qhn_euler_voight_series F hs).2]

theorem hom_qnr_residue (h : HomQnrVoight2623 F) :
    HomQhnResidue F (homQnrCoefficient F).toNNReal := by
  have hp := hom_qnr_positive F
  refine ⟨(Real.toNNReal_pos.mpr hp).ne', ?_⟩
  rw [Real.coe_toNNReal _ hp.le]
  exact hom_qnr_limit F h

theorem hom_qnr_iff (h : HomQnrVoight2623 F) (ρ : ℝ≥0) :
    HomQhnResidue F ρ ↔ (ρ : ℝ) = homQnrCoefficient F := by
  constructor
  · exact fun hρ => tendsto_nhds_unique hρ.2 (hom_qnr_limit F h)
  · intro he
    have eq : ρ = (homQnrCoefficient F).toNNReal :=
      NNReal.coe_injective (by rw [Real.coe_toNNReal _ (hom_qnr_positive F).le, he])
    exact eq.symm ▸ hom_qnr_residue F h

theorem hom_qnr_exists_unique (h : HomQnrVoight2623 F) :
    ∃! ρ : ℝ≥0, 0 < ρ ∧ HomQhnResidue F ρ :=
  ⟨_, ⟨Real.toNNReal_pos.mpr (hom_qnr_positive F), hom_qnr_residue F h⟩,
    fun _ hρ => hom_qhn_residue_unique F hρ.2 (hom_qnr_residue F h)⟩

end Formula

section Unitary

variable (F : Type) [Field F] [NumberField F]

/-- Group by absolute norm, counting ideals once apiece with no coprimality cuts. -/
theorem hom_qnr_group {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => ((normFiber (1 : (Ideal (𝓞 F))⁰) n).card : ℂ) *
      (n : ℂ) ^ (-s)) (∑' I : (Ideal (𝓞 F))⁰, (Nat.card (𝓞 F ⧸ I.val) : ℂ) ^ (-s)) := by
  apply unitary_full_group
  exact (Summable.of_norm (hom_qnr_series F hs).1).hasSum.congr_fun
    fun I => by rw [(hom_qnr_norm F I).1]

/-- The pre-existing analytic input, with its summability clause proved separately. -/
theorem hom_qnr_unitary (h : HomQnrVoight2623 F) :
    UnitaryVoight F ∧ fullZetaResidue F = homQnrCoefficient F := by
  obtain ⟨H, he, hd, hs⟩ := hom_qnr_regularize F h
  exact ⟨⟨_, H, hom_qnr_positive F, he, hd, fun s h' => ⟨hom_qhn_voight_summable F h',
    hs s h'⟩⟩, unitary_voight_residue he hd hs⟩

/-- Recover the identical witness through the existing #72 API. -/
theorem hom_qnr_from_unitary (h : HomQnrVoight2623 F) :
    0 < fullZetaResidue F ∧ HomQhnResidue F (homQnrCoefficient F).toNNReal := by
  obtain ⟨hv, he⟩ := hom_qnr_unitary F h
  rw [← he]
  exact hom_qhn_residue_voight_value F hv

end Unitary

/-- All constants can be checked directly over the rational field. The free
unit group has rank zero, so the determinant defining the regulator is empty. -/
theorem hom_qnr_rat_coefficient : homQnrCoefficient ℚ = 1 := by
  have hr : NumberField.Units.regulator ℚ = 1 := by
    let w := Rat.infinitePlace
    letI : IsEmpty {v : InfinitePlace ℚ // v ≠ w} :=
      ⟨fun v => v.property (Subsingleton.elim _ _)⟩
    let e : {v // v ≠ w} ≃ Fin (NumberField.Units.rank ℚ) :=
      Fintype.equivOfCardEq (by
        rw [Fintype.card_fin, NumberField.Units.rank, Fintype.card_subtype_compl,
          Fintype.card_ofSubsingleton])
    rw [NumberField.Units.regulator_eq_det ℚ w e, Matrix.det_isEmpty, abs_one]
  have hw : NumberField.Units.torsionOrder ℚ = 2 :=
    NumberField.Units.torsionOrder_eq_two_of_odd_finrank (by rw [Module.finrank_self]; exact odd_one)
  have h := Module.finrank_self ℚ
  rw [homQnrCoefficient, hr, hw, nrRealPlaces_eq_one_of_finrank_eq_one h,
    nrComplexPlaces_eq_zero_of_finrank_eq_one h, Rat.classNumber_eq, NumberField.discr_rat]
  norm_num

/-- The source premise itself is provable over ℚ by reindexing by n+1. -/
theorem hom_qnr_rat : HomQnrVoight2623 ℚ := by
  refine ⟨riemannZeta, fun s hs => (differentiableAt_riemannZeta hs.2).differentiableWithinAt,
    ?_, by rw [hom_qnr_rat_coefficient, Complex.ofReal_one]; exact riemannZeta_residue_one⟩
  intro s hs
  let e : ℕ ≃ (Ideal (𝓞 ℚ))⁰ :=
    { toFun := fun n => ⟨Ideal.span {((n + 1 : ℕ) : 𝓞 ℚ)},
        Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mp
          (by rw [degreeOne_absNorm_span (Module.finrank_self ℚ)]; exact Nat.succ_pos _)⟩
      invFun := fun I => Ideal.absNorm I.val - 1
      left_inv := fun n => by
        dsimp only
        rw [degreeOne_absNorm_span (Module.finrank_self ℚ), Nat.add_sub_cancel]
      right_inv := fun I => Subtype.ext (by
        dsimp only
        rw [Nat.sub_add_cancel (hom_qnr_norm ℚ I).2,
          degreeOne_span_absNorm (Module.finrank_self ℚ)]) }
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, ← e.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [(hom_qnr_norm ℚ (e n)).1, Complex.cpow_neg, one_div]
  have hn : Ideal.absNorm (e n).val = n + 1 :=
    degreeOne_absNorm_span (Module.finrank_self ℚ) _
  rw [hn, Nat.cast_add, Nat.cast_one]

end Manin
