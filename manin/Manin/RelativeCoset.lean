import Manin.RelativeResidue
import Manin.TubeCondition

/-! Proposition 9.2, Step 4. A coset cuts the fixed slice inside
one residue level. Only the partition cells have to be measurable. -/

namespace Manin

open MeasureTheory Set

variable {X Z : Type*} [MeasurableSpace X] [Fintype Z] {μ : Measure X}
    {T : Set X} {D : Z → Set X} {M : ℝ}
    (hT : T = ⋃ z, D z) (hd : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hm : ∀ z, MeasurableSet (D z)) (hM : 0 < M) (he : ∀ z, μ.real (D z) = M)

include hT hd hm hM he

/-- Bound the conditional outer measure of an arbitrary event by the
fraction of cells that can meet it. -/
theorem relative_event_level {B : Type*} [DecidableEq B] (L : Z → B) (b : B)
    {S : Set X} (h : ∀ z, ∀ x ∈ D z, x ∈ S → L z = b) :
    (ProbabilityTheory.cond μ T).real S ≤
      ((Finset.univ.filter (fun z => L z = b)).card : ℝ) / Fintype.card Z := by
  let E := Finset.univ.filter (fun z => L z = b)
  have ht : MeasurableSet T := by rw [hT]; exact MeasurableSet.iUnion hm
  have hsub : T ∩ S ⊆ ⋃ z ∈ E, D z := by
    rintro x ⟨hx,hxs⟩
    rw [hT] at hx
    obtain ⟨z,hz⟩ := mem_iUnion.mp hx
    exact mem_iUnion₂.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h z x hz hxs⟩,hz⟩
  calc
    _ = (ProbabilityTheory.cond μ T).real (T ∩ S) := by
      rw [measureReal_def,measureReal_def,ProbabilityTheory.cond_inter_self ht S μ]
    _ ≤ (ProbabilityTheory.cond μ T).real (⋃ z ∈ E, D z) := measureReal_mono hsub
    _ = _ := cond_real_tube_points hT hd hm hM he E

theorem relative_coset {p m : ℕ} [Fact p.Prime] {C : ℝ}
    {f : X → ℚ_[p]} {c : ℚ_[p]} {L : Z → ZMod p}
    (hm' : 0 < m) (h : RelativeResidue f c m D L)
    (hcap : ∀ b, ((Finset.univ.filter (fun z => L z = b)).card : ℝ) /
      Fintype.card Z ≤ C / p) (u : ℚ_[p]) :
    (ProbabilityTheory.cond μ T).real {x | f x - u ∈ (PadicInt.subring p).toAddSubgroup}
      ≤ C / p := by
  obtain ⟨b,hb⟩ := relative_residue_coset hm' h u
  exact (relative_event_level hT hd hm hM he L b
    (S := {x | f x - u ∈ (PadicInt.subring p).toAddSubgroup}) hb).trans (hcap b)

end Manin
