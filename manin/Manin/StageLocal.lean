import Mathlib.Probability.ConditionalProbability
import Manin.ReferenceTail

/-! §3. Normalize the original local measures below the cutoff and the
reference restrictions thereafter. Advancing the cutoff changes one law. -/

namespace Manin
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsFiniteMeasure (μ i)]
    {S : ∀ i, Set (X i)}

noncomputable def stageLocal (μ : ∀ i, Measure (X i)) (S : ∀ i, Set (X i))
    (n i : ℕ) : Measure (X i) :=
  ProbabilityTheory.cond (μ i) (if i < n then univ else S i)

omit [∀ i, IsFiniteMeasure (μ i)] in
theorem univ_mass_ne_zero (hp : ∀ i, μ i (S i) ≠ 0) (i : ℕ) : μ i univ ≠ 0 :=
  (lt_of_lt_of_le (pos_iff_ne_zero.mpr (hp i)) (measure_mono (subset_univ _))).ne'

theorem stageLocal_probability (hp : ∀ i, μ i (S i) ≠ 0) (n i : ℕ) :
    IsProbabilityMeasure (stageLocal μ S n i) := by
  apply cond_isProbabilityMeasure
  split
  · exact univ_mass_ne_zero hp i
  · exact hp i

theorem stageLocal_initial (hp : ∀ i, μ i (S i) ≠ 0) {n i : ℕ} (hi : i < n) :
    μ i univ • stageLocal μ S n i = μ i := by
  rw [stageLocal,if_pos hi,ProbabilityTheory.cond,Measure.restrict_univ,smul_smul,
    ENNReal.mul_inv_cancel (univ_mass_ne_zero hp _) (measure_ne_top _ _),one_smul]

theorem stageLocal_restrict (hp : ∀ i, μ i (S i) ≠ 0) (n : ℕ) :
    (stageLocal μ S (n+1) n).restrict (S n) =
      ((μ n univ)⁻¹ * μ n (S n)) • stageLocal μ S n n := by
  simp only [stageLocal,if_pos (Nat.lt_succ_self n),if_neg (lt_irrefl n),
    ProbabilityTheory.cond,Measure.restrict_univ,Measure.restrict_smul,smul_smul,
    mul_assoc,ENNReal.mul_inv_cancel (hp n) (measure_ne_top _ _),mul_one]

omit [∀ i, IsFiniteMeasure (μ i)] in
theorem stageLocal_stable {n i : ℕ} (hi : i ≠ n) :
    stageLocal μ S (n+1) i = stageLocal μ S n i := by
  simp only [stageLocal,show i < n+1 ↔ i < n by omega]

omit [∀ i, IsFiniteMeasure (μ i)] in
theorem stageLocal_reference {n i : ℕ} (hi : n ≤ i) (hS : MeasurableSet (S i)) :
    ∀ᵐ x ∂stageLocal μ S n i, x ∈ S i := by
  rw [stageLocal,if_neg (not_lt.mpr hi)]
  exact ae_cond_mem hS

theorem referenceTail_succ {a : ℕ → ℝ} (hp : ∀ i, 0 < a i)
    (hs : Summable fun i => ‖a i - 1‖) (n : ℕ) :
    referenceTail a n = a n * referenceTail a (n+1) := by
  have h := (reference_product_split hp hs n).symm.trans (reference_product_split hp hs (n+1))
  rw [Finset.prod_range_succ,mul_assoc] at h
  exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ => (hp i).ne') h

end Manin
