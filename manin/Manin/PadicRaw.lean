import Manin.PadicCoordinates
import Manin.PadicCondition
import Manin.PadicCellMass

/-! The raw chart gives the same cell mass at good and exceptional
points. Only the good points need a leading coefficient and parameter. -/
namespace Manin
open MeasureTheory ProbabilityTheory Set

variable {p m d : ℕ} [Fact p.Prime] {D : Type*} [MeasurableSpace D]
    [MeasurableSpace ℤ_[p]] [OpensMeasurableSpace ℤ_[p]] [MeasurableAdd ℤ_[p]]
    {μ : Measure D} {U V : Set D} {f : D → ℚ_[p]}
    {σ : Measure ℤ_[p]} [σ.IsAddLeftInvariant] [IsProbabilityMeasure σ]

def PadicRaw (σ : Measure ℤ_[p]) (μ : Measure D) (f : D → ℚ_[p]) (m d : ℕ)
    (U : Set D) (good : Prop) : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (ν : Measure Y) (c : Y × ℤ_[p] → D)
    (L : D → Y × ℤ_[p]), SFinite ν ∧ ν.real univ = 1 / (p : ℝ) ^ d ∧
    PadicChart μ U ν σ c L ∧
    (good → ∃ (B : Y → ℤ_[p] → ℤ_[p]) (a : ZMod p), a ≠ 0 ∧
      (∀ y, PadicNumerator (B y)) ∧ (∀ y, PadicInt.toZMod (B y 0) = a) ∧
      ∀ x ∈ U, f x =
        (B (L x).1 (p * (L x).2) : ℚ_[p]) / ((p : ℚ_[p]) * ((L x).2 : ℚ_[p])) ^ m)

theorem padic_raw_cell {good : Prop} (h : PadicRaw σ μ f m d U good) (hUV : U ⊆ V) :
    MeasurableSet U ∧ μ.real U = ((p : ℝ) - 1) / (p : ℝ) ^ (d + 1) ∧
    (good → PadicPoint (cond μ V) f m U) := by
  obtain ⟨Y,_,ν,c,L,hfin,hν,h,hb⟩ := h
  refine ⟨h.cell,padic_cell_mass σ h.param h.law.symm hν,?_⟩
  intro hg
  obtain ⟨B,a,ha,hb',h0,hf⟩ := hb hg
  have hc : PadicChart (cond μ V) U ((μ V)⁻¹ • ν) σ c L :=
    ⟨h.cell,h.param,h.coord,h.unit,h.image,h.left,padic_chart_cond_law hUV h.law⟩
  haveI := padic_chart_cond_sfinite μ V ν
  exact padic_point_of_chart hc B hb' ha h0 hf

end Manin
