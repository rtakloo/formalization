import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.ConditionalProbability
import Mathlib.Data.ENNReal.BigOperators

/-! Conclusion in case (S), after Proposition 9.2. Conditioning the
adelic product on a rectangle changes only the finitely many specified
places. The mass of the whole rectangle remains as a scalar. -/

namespace Manin

open MeasureTheory Set
open scoped ENNReal

variable {ι : Type*} {X : ι → Type*} [∀ v, MeasurableSpace (X v)]
    (m : ∀ v, Measure (X v)) [∀ v, IsProbabilityMeasure (m v)]
    (S : Finset ι) (C : ∀ v, Set (X v))

omit [∀ v, MeasurableSpace (X v)] in
theorem relative_rectangle_pi (hS : ∀ v ∉ S, C v = univ) :
    Set.pi univ C = Set.pi (S : Set ι) C := by
  ext x
  constructor
  · exact fun hx v _ => hx v (mem_univ _)
  · intro hx v _
    by_cases h : v ∈ S
    · exact hx v h
    · rw [hS v h]; exact mem_univ _

theorem relative_rectangle_measurable (hC : ∀ v, MeasurableSet (C v))
    (hS : ∀ v ∉ S, C v = univ) : MeasurableSet (Set.pi univ C) := by
  rw [relative_rectangle_pi S C hS]
  exact MeasurableSet.pi S.countable_toSet fun v _ => hC v

theorem relative_rectangle_mass (hC : ∀ v, MeasurableSet (C v))
    (hS : ∀ v ∉ S, C v = univ) :
    Measure.infinitePi m (Set.pi univ C) = ∏ v ∈ S, m v (C v) := by
  rw [relative_rectangle_pi S C hS]
  exact Measure.infinitePi_pi m fun v _ => hC v

theorem relative_rectangle_pos (hC : ∀ v, MeasurableSet (C v))
    (hS : ∀ v ∉ S, C v = univ) (hpos : ∀ v, 0 < m v (C v)) :
    0 < Measure.infinitePi m (Set.pi univ C) := by
  rw [relative_rectangle_mass m S C hC hS]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun v _ => (hpos v).ne')

theorem relative_rectangle_outside (hS : ∀ v ∉ S, C v = univ) (v : ι) (hv : v ∉ S) :
    ProbabilityTheory.cond (m v) (C v) = m v := by
  rw [hS v hv, ProbabilityTheory.cond_univ]

theorem relative_rectangle_cond (hC : ∀ v, MeasurableSet (C v))
    (hS : ∀ v ∉ S, C v = univ) (hpos : ∀ v, 0 < m v (C v)) :
    letI : ∀ v, IsProbabilityMeasure (ProbabilityTheory.cond (m v) (C v)) :=
      fun v => ProbabilityTheory.cond_isProbabilityMeasure (hpos v).ne'
    ProbabilityTheory.cond (Measure.infinitePi m) (Set.pi univ C) =
      Measure.infinitePi (fun v => ProbabilityTheory.cond (m v) (C v)) := by
  classical
  letI : ∀ v, IsProbabilityMeasure (ProbabilityTheory.cond (m v) (C v)) :=
    fun v => ProbabilityTheory.cond_isProbabilityMeasure (hpos v).ne'
  apply Measure.eq_infinitePi
  intro s t ht
  let U (v : ι) := if v ∈ s then t v else univ
  have hU (v) : MeasurableSet (U v) := by
    by_cases hv : v ∈ s
    · simpa only [U,if_pos hv] using ht v hv
    · simp [U,hv]
  have hUS (v) (hv : v ∉ S ∪ s) : C v = univ :=
    hS v (fun h => hv (Finset.mem_union.mpr (Or.inl h)))
  have hbox : Set.pi univ C ∩ Set.pi (s : Set ι) t =
      Set.pi univ (fun v => C v ∩ U v) := by
    ext x
    constructor
    · rintro ⟨hc,hs⟩ v _
      refine ⟨hc v (mem_univ _),?_⟩
      by_cases hv : v ∈ s
      · simpa only [U,if_pos hv] using hs v hv
      · simp [U,hv]
    · intro hx
      refine ⟨fun v hv => (hx v hv).1,fun v hv => ?_⟩
      simpa only [U,if_pos (show v ∈ s from hv)] using (hx v (mem_univ _)).2
  have hcut (v) (hv : v ∉ S ∪ s) : C v ∩ U v = univ := by
    have hs : v ∉ s := fun h => hv (Finset.mem_union.mpr (Or.inr h))
    simp [hUS v hv,U,hs]
  have hprod : (∏ v ∈ s, ProbabilityTheory.cond (m v) (C v) (t v)) =
      ∏ v ∈ S ∪ s, ProbabilityTheory.cond (m v) (C v) (U v) := by
    calc
      _ = ∏ v ∈ s, ProbabilityTheory.cond (m v) (C v) (U v) :=
        Finset.prod_congr rfl fun v hv => by simp only [U,if_pos hv]
      _ = _ := Finset.prod_subset Finset.subset_union_right fun v _ hv => by
        simp only [U,if_neg hv,measure_univ]
  have hinv : (∏ v ∈ S ∪ s, m v (C v))⁻¹ = ∏ v ∈ S ∪ s, (m v (C v))⁻¹ :=
    ENNReal.prod_inv_distrib (by
      intro i _ _ _ _
      exact Or.inl (hpos i).ne')
  rw [ProbabilityTheory.cond_apply (relative_rectangle_measurable S C hC hS),hbox,
    relative_rectangle_mass m (S ∪ s) C hC hUS,
    relative_rectangle_mass m (S ∪ s) (fun v => C v ∩ U v) (fun v => (hC v).inter (hU v)) hcut,
    hinv,← Finset.prod_mul_distrib,hprod]
  exact Finset.prod_congr rfl fun v _ => (ProbabilityTheory.cond_apply (hC v) (m v) (U v)).symm

theorem relative_rectangle_restrict (hC : ∀ v, MeasurableSet (C v))
    (hS : ∀ v ∉ S, C v = univ) (hpos : ∀ v, 0 < m v (C v)) :
    letI : ∀ v, IsProbabilityMeasure (ProbabilityTheory.cond (m v) (C v)) :=
      fun v => ProbabilityTheory.cond_isProbabilityMeasure (hpos v).ne'
    (Measure.infinitePi m).restrict (Set.pi univ C) =
      (∏ v ∈ S, m v (C v)) •
        Measure.infinitePi (fun v => ProbabilityTheory.cond (m v) (C v)) := by
  have hp := relative_rectangle_pos m S C hC hS hpos
  rw [← relative_rectangle_cond m S C hC hS hpos,← relative_rectangle_mass m S C hC hS,
    ProbabilityTheory.cond,smul_smul,ENNReal.mul_inv_cancel hp.ne' (measure_ne_top _ _),one_smul]

end Manin
