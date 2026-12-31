import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.Algebra.MvPolynomial

/-! §6. In affine coordinates a nonzero polynomial cuts out a null set for
a product of atomless measures, in particular for local additive Haar measure. -/

namespace Manin

open MeasureTheory

theorem measure_zero_mvPolynomial_of_noAtoms {K : Type*} [NormedField K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    (μ : Measure K) [SigmaFinite μ] [NoAtoms μ] {d : ℕ} {p : MvPolynomial (Fin d) K}
    (hp : p ≠ 0) : Measure.pi (fun _ : Fin d => μ) {x | MvPolynomial.eval x p = 0} = 0 := by
  induction d with
  | zero =>
    have hz : {x | MvPolynomial.eval x p = 0} = ∅ := by
      apply Set.eq_empty_of_forall_not_mem
      intro x hx
      change MvPolynomial.eval x p = 0 at hx
      apply hp
      obtain ⟨a, rfl⟩ := (MvPolynomial.isEmptyRingEquiv K (Fin 0)).symm.surjective p
      rw [MvPolynomial.isEmptyRingEquiv_symm_apply, MvPolynomial.eval_C] at hx
      rw [hx, map_zero]
    rw [hz, measure_empty]
  | succ n ih =>
    obtain ⟨i, hi⟩ := MvPolynomial.support_finSuccEquiv_nonempty hp
    have hc := Polynomial.mem_support_iff.mp hi
    have hae : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ),
        MvPolynomial.eval x ((MvPolynomial.finSuccEquiv K n p).coeff i) ≠ 0 := by
      simpa only [ae_iff, not_not] using ih hc
    have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
    have hm : MeasurableSet {x | MvPolynomial.eval x p = 0} :=
      (isClosed_eq p.continuous_eval continuous_const).measurableSet
    rw [← he.measure_preimage hm.nullMeasurableSet,
      Measure.prod_apply_symm (he.measurable hm), ← lintegral_zero]
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    have hne : Polynomial.map (MvPolynomial.eval x) (MvPolynomial.finSuccEquiv K n p) ≠ 0 := by
      intro h
      apply hx
      rw [← Polynomial.coeff_map, h, Polynomial.coeff_zero]
    change μ {y | MvPolynomial.eval
      (@Fin.insertNth n (fun _ => K) 0 y x) p = 0} = 0
    simp only [Fin.insertNth_zero', MvPolynomial.eval_eq_eval_mv_eval']
    exact (Polynomial.finite_setOf_isRoot hne).measure_zero μ

theorem measure_zero_mvPolynomial {K : Type*} [NontriviallyNormedField K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [LocallyCompactSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure] {d : ℕ} {p : MvPolynomial (Fin d) K}
    (hp : p ≠ 0) : Measure.pi (fun _ : Fin d => μ) {x | MvPolynomial.eval x p = 0} = 0 :=
  measure_zero_mvPolynomial_of_noAtoms μ hp

end Manin
