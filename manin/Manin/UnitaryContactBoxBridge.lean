import Manin.UnitaryContactExpansion
import Manin.VolumeBound
import Mathlib.MeasureTheory.Measure.Real

/-! A geometric route to the complementary box input in the finite contact
replacement. The cells are disjoint pieces of a reference-inserted adelic
space. Exact disintegration is stated per cell, so the bound on their sum is
derived from the volume estimate rather than assumed. Identifying these
cells and their integrals with the manuscript's contact model is separate. -/

namespace Manin

open Finset MeasureTheory Set
open scoped ENNReal

variable {F : Finset ℕ} {A : ↥F → Type*} [∀ p, Fintype (A p)]
  {Y W : Type*} [MeasurableSpace Y] [NormedAddCommGroup W]

/-- A measurable disjoint partition into translated height-ball cells,
with exact disintegration of every complementary contact tuple, supplies
`UnitaryContactBox`. The resulting constant uses only the ball radius,
the uniform integrand bound and the uniform scale bound. -/
theorem unitary_contact_box_of_partition
    (ν : Measure Y) (u : Y → W) (hb : VolumeBoxBound ν u)
    (m : ∀ p, A p → ℝ) (hm : ∀ p x, 0 ≤ m p x)
    (f : (∀ p, A p) → ℂ) (r K C : ℝ) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (center : ∀ D : Finset ↥F, (∀ p : ↥D, A p) → W)
    (cell : ∀ D : Finset ↥F, (∀ p : ↥D, A p) →
      (∀ p : {p // p ∉ D}, A p) → Set Y)
    (hcell_meas : ∀ D a b, MeasurableSet (cell D a b))
    (hcell_disjoint : ∀ D a b b', b ≠ b' → Disjoint (cell D a b) (cell D a b'))
    (hcell_ball : ∀ D a b, cell D a b ⊆ u ⁻¹' Metric.closedBall (center D a) r)
    (Φ : ∀ D : Finset ↥F, (∀ p : ↥D, A p) → Y → ℂ)
    (hΦ_bound : ∀ D a y, ‖Φ D a y‖ ≤ K)
    (scale : ∀ D : Finset ↥F, (∀ p : ↥D, A p) → ℂ)
    (hscale : ∀ D a, ‖scale D a‖ ≤ C)
    (hdis : ∀ D a b,
      IntegrableOn (Φ D a) (cell D a b) ν ∧
      ((↑(∏ p : {p // p ∉ D}, m p (b p)) : ℂ) *
        f ((Equiv.piEquivPiSubtypeProd (· ∈ D) A).symm (a, b)) =
        scale D a * ∫ y in cell D a b, Φ D a y ∂ν)) :
    ∃ M : ℝ, 0 ≤ M ∧ UnitaryContactBox m f M := by
  classical
  obtain ⟨V, hV, hball⟩ := hb r
  refine ⟨C * K * V.toReal,
    mul_nonneg (mul_nonneg hC hK) ENNReal.toReal_nonneg, ?_⟩
  intro D _ a
  let B := ∀ p : {p // p ∉ D}, A p
  have hfin (b : B) : ν (cell D a b) ≠ ⊤ := by
    exact ((measure_mono (hcell_ball D a b)).trans_lt
      ((hball (center D a)).trans_lt (lt_top_iff_ne_top.mpr hV))).ne
  have hpair : PairwiseDisjoint (↑(Finset.univ : Finset B)) (cell D a) := by
    intro b _ b' _ hne
    exact hcell_disjoint D a b b' hne
  have hunion : (⋃ b ∈ (Finset.univ : Finset B), cell D a b) ⊆
      u ⁻¹' Metric.closedBall (center D a) r := by
    intro y hy
    simp only [mem_iUnion] at hy
    obtain ⟨b, _, hby⟩ := hy
    exact hcell_ball D a b hby
  have hsum : (∑ b : B, ν.real (cell D a b)) ≤ V.toReal := by
    have hmeas : ∀ b ∈ (Finset.univ : Finset B), MeasurableSet (cell D a b) := by
      intro b _
      exact hcell_meas D a b
    have hmeasure : ν.real (⋃ b ∈ (Finset.univ : Finset B), cell D a b) =
        ∑ b : B, ν.real (cell D a b) := by
      simpa using measureReal_biUnion_finset hpair hmeas
        (fun b _ => hfin b)
    rw [← hmeasure]
    exact (measureReal_mono hunion ((hball (center D a)).trans_lt
      (lt_top_iff_ne_top.mpr hV)).ne).trans
        (ENNReal.toReal_mono hV (hball (center D a)))
  calc
    (∑ b : B, (∏ p : {p // p ∉ D}, m p (b p)) *
      ‖f ((Equiv.piEquivPiSubtypeProd (· ∈ D) A).symm (a, b))‖) ≤
        ∑ b : B, (C * K) * ν.real (cell D a b) := by
          apply Finset.sum_le_sum
          intro b _
          have hw : 0 ≤ ∏ p : {p // p ∉ D}, m p (b p) :=
            prod_nonneg fun p _ => hm p (b p)
          have hint : ‖∫ y in cell D a b, Φ D a y ∂ν‖ ≤
              K * ν.real (cell D a b) :=
            norm_setIntegral_le_of_norm_le_const_ae
              (lt_top_iff_ne_top.mpr (hfin b))
              (Filter.Eventually.of_forall (fun y => hΦ_bound D a y))
          calc
            _ = ‖(↑(∏ p : {p // p ∉ D}, m p (b p)) : ℂ) *
                f ((Equiv.piEquivPiSubtypeProd (· ∈ D) A).symm (a, b))‖ := by
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                    abs_of_nonneg hw]
            _ = ‖scale D a * ∫ y in cell D a b, Φ D a y ∂ν‖ := by
                  rw [(hdis D a b).2]
            _ = ‖scale D a‖ * ‖∫ y in cell D a b, Φ D a y ∂ν‖ := norm_mul _ _
            _ ≤ C * (K * ν.real (cell D a b)) :=
              (mul_le_mul_of_nonneg_right (hscale D a) (norm_nonneg _)).trans
                (mul_le_mul_of_nonneg_left hint hC)
            _ = (C * K) * ν.real (cell D a b) := by ring
    _ = (C * K) * ∑ b : B, ν.real (cell D a b) := by rw [Finset.mul_sum]
    _ ≤ C * K * V.toReal := mul_le_mul_of_nonneg_left hsum (mul_nonneg hC hK)

end Manin
