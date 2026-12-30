import Manin.ReferenceSets
import Manin.StageLocal
import Manin.ProductRestriction

/-! §3. At stage n the first n coordinates carry the original measures.
All later coordinates carry the normalized reference measures, with the
tail product restoring the total mass. -/

namespace Manin

open MeasureTheory Set
open scoped ENNReal

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] {S : ∀ i, Set (X i)}

theorem ae_reference_product {p : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (p i)]
    (hS : ∀ i, MeasurableSet (S i)) {n : ℕ}
    (h : ∀ i ≥ n, ∀ᵐ x ∂p i, x ∈ S i) :
    ∀ᵐ x ∂Measure.infinitePi p, x ∈ referenceCylinder (fun i (x : ∀ j, X j) => x i) S n := by
  simp only [referenceCylinder, mem_setOf_eq]
  apply ae_all_iff.mpr
  intro i
  by_cases hi : n ≤ i
  · suffices ∀ᵐ x ∂Measure.infinitePi p, x i ∈ S i from this.mono fun _ hx _ => hx
    rw [ae_iff]
    have he : {x : ∀ j, X j | x i ∉ S i} =
        Set.pi (↑({i} : Finset ℕ)) (fun j => (S j)ᶜ) := by
      ext x
      simp
    rw [he,Measure.infinitePi_pi _ (fun j _ => (hS j).compl),Finset.prod_singleton]
    exact ae_iff.mp (h i hi)
  exact Filter.Eventually.of_forall fun _ h' => (hi h').elim

variable {μ : ∀ i, Measure (X i)} [∀ i, IsFiniteMeasure (μ i)]

noncomputable def restrictedStage (hp : ∀ i, μ i (S i) ≠ 0) (n : ℕ) :
    Measure (∀ i, X i) :=
  letI := stageLocal_probability hp n
  ENNReal.ofReal (referenceTail (fun i => (μ i).real (S i)) n) •
    ((∏ i ∈ Finset.range n, μ i univ) • Measure.infinitePi (stageLocal μ S n))

theorem restrictedStage_support (hp : ∀ i, μ i (S i) ≠ 0)
    (hS : ∀ i, MeasurableSet (S i)) (n : ℕ) :
    (restrictedStage hp n).restrict (referenceCylinder (fun i (x : ∀ j, X j) => x i) S n) =
      restrictedStage hp n := by
  letI := stageLocal_probability hp n
  have h := ae_reference_product (p := stageLocal μ S n) hS (n := n)
    (fun i hi => stageLocal_reference hi (hS i))
  unfold restrictedStage
  rw [Measure.restrict_smul,Measure.restrict_smul,Measure.restrict_eq_self_of_ae_mem h]

theorem reference_mass_pos (hp : ∀ i, μ i (S i) ≠ 0) (i : ℕ) : 0 < (μ i).real (S i) :=
  ENNReal.toReal_pos (hp i) (measure_ne_top _ _)

theorem restrictedStage_compat (hp : ∀ i, μ i (S i) ≠ 0)
    (hS : ∀ i, MeasurableSet (S i)) (hs : Summable fun i => ‖(μ i).real (S i) - 1‖)
    (n : ℕ) :
    (restrictedStage hp (n+1)).restrict
      (referenceCylinder (fun i (x : ∀ j, X j) => x i) S n) = restrictedStage hp n := by
  letI := stageLocal_probability hp n
  letI := stageLocal_probability hp (n+1)
  let B := fun n => referenceCylinder (fun i (x : ∀ j, X j) => x i) S n
  let U := {x : ∀ i, X i | x n ∈ S n}
  have hu : MeasurableSet U := measurable_pi_apply n (hS n)
  have hB : B n = U ∩ B (n+1) := by
    ext x
    constructor
    · exact fun h => ⟨h n le_rfl,fun i hi => h i (by omega)⟩
    · rintro ⟨hn,h⟩ i hi
      rcases hi.eq_or_lt with rfl|hi
      · exact hn
      exact h i hi
  have hc : (μ n univ)⁻¹ * μ n (S n) ≠ 0 :=
    mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) (hp n)
  have hc' : (μ n univ)⁻¹ * μ n (S n) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (univ_mass_ne_zero hp _)) (measure_ne_top _ _)
  have he := infinitePi_restrict_coordinate (p := stageLocal μ S (n+1))
    (q := stageLocal μ S n) (hS n) hc hc' (fun _ h => stageLocal_stable h)
    (stageLocal_restrict hp n)
  change (restrictedStage hp (n+1)).restrict (B n) = _
  rw [hB,← Measure.restrict_restrict hu,restrictedStage_support hp hS]
  unfold restrictedStage
  rw [Measure.restrict_smul,Measure.restrict_smul,he,smul_smul,smul_smul,smul_smul,
    Finset.prod_range_succ,referenceTail_succ (reference_mass_pos hp) hs n,
    ENNReal.ofReal_mul (reference_mass_pos hp n).le,measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [← mul_assoc _ _ (μ n univ),mul_assoc _ (μ n univ),← mul_assoc (μ n univ),
    ENNReal.mul_inv_cancel (univ_mass_ne_zero hp _) (measure_ne_top _ _),one_mul]
  ac_rfl

end Manin
