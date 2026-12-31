import Manin.ChartTransport
import Manin.PadicPoint
import Manin.PadicProduct

/-! Lemma 6.3. Push the uniform law and the translation through the same
product chart on one good residue cell. -/
namespace Manin
open MeasureTheory Set

variable {p : ℕ} [Fact p.Prime] {D Y : Type*} [MeasurableSpace D] [MeasurableSpace Y]
    {μ : Measure D} {U : Set D}

noncomputable def padicNormalUnit (z : ℤ_[p]) : ℤ_[p]ˣ :=
  open scoped Classical in
  if h : IsUnit z then h.unit else 1

theorem padic_normal_unit_eq {z : ℤ_[p]} (h : PadicInt.toZMod z ≠ 0) :
    (padicNormalUnit z : ℤ_[p]) = z := by
  rw [padicNormalUnit,dif_pos (padic_unit_iff_residue.mpr h)]
  rfl

theorem chart_mass_of_restriction {A : Type*} [MeasurableSpace A] {ν : Measure A}
    {c : A → D} {S : Set A} (hc : Measurable c)
    (h : (ν.restrict S).map c = μ.restrict U) : μ.real U = ν.real S := by
  rw [← measureReal_restrict_apply_univ (μ := μ) U, ← h, measureReal_def, Measure.map_apply hc
    MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, measureReal_def]

variable [MeasurableSpace ℤ_[p]] [OpensMeasurableSpace ℤ_[p]] [MeasurableAdd ℤ_[p]]
    {ν : Measure Y} {σ : Measure ℤ_[p]} [SFinite ν] [SFinite σ] [σ.IsAddLeftInvariant]
    {c : Y × ℤ_[p] → D} {L : D → Y × ℤ_[p]}

/-- It suffices to have the inverse identity on the part of the chart
where the normal coordinate is a unit. -/
structure PadicChart (μ : Measure D) (U : Set D) (ν : Measure Y) (σ : Measure ℤ_[p])
    (c : Y × ℤ_[p] → D) (L : D → Y × ℤ_[p]) : Prop where
  cell : MeasurableSet U
  param : Measurable c
  coord : Measurable L
  unit : ∀ x ∈ U, PadicInt.toZMod (L x).2 ≠ 0
  image : ∀ q, PadicInt.toZMod q.2 ≠ 0 → c q ∈ U
  left : ∀ q, PadicInt.toZMod q.2 ≠ 0 → L (c q) = q
  law : ((ν.prod σ).restrict {q | PadicInt.toZMod q.2 ≠ 0}).map c = μ.restrict U

def padicCell (U : Set D) (L : D → Y × ℤ_[p]) (t : (ZMod p)ˣ) : Set D :=
  {x ∈ U | padicResidue (padicNormalUnit (L x).2) = t}

omit [MeasurableAdd ℤ_[p]] [SFinite ν] [SFinite σ] [σ.IsAddLeftInvariant] in
theorem padic_cell_measurable (h : PadicChart μ U ν σ c L) (t : (ZMod p)ˣ) :
    MeasurableSet (padicCell U L t) := by
  have he : padicCell U L t = U ∩ (Prod.snd ∘ L) ⁻¹' {z | PadicInt.toZMod z = (t : ZMod p)} := by
    ext x
    refine and_congr_right fun hx => ?_
    rw [Units.ext_iff]
    change PadicInt.toZMod (padicNormalUnit (L x).2 : ℤ_[p]) = _ ↔ _
    rw [padic_normal_unit_eq (h.unit x hx)]
    rfl
  rw [he]
  exact h.cell.inter ((padic_fiber_measurable (t : ZMod p)).preimage h.coord.snd)

omit [MeasurableAdd ℤ_[p]] [SFinite ν] [SFinite σ] [σ.IsAddLeftInvariant] in
theorem padic_chart_fiber (h : PadicChart μ U ν σ c L) (t : (ZMod p)ˣ) :
    ((ν.prod σ).restrict {q | PadicInt.toZMod q.2 = (t : ZMod p)}).map c =
      μ.restrict (padicCell U L t) := by
  let F := {q : Y × ℤ_[p] | PadicInt.toZMod q.2 = (t : ZMod p)}
  let A := {q : Y × ℤ_[p] | PadicInt.toZMod q.2 ≠ 0}
  have hf : F ⊆ A := fun q hq => (show PadicInt.toZMod q.2 = _ from hq).trans_ne t.ne_zero
  have ha : MeasurableSet A := (padic_units_measurable p).preimage measurable_snd
  rw [← Measure.restrict_restrict_of_subset hf]
  refine chart_map_restrict_subset h.param h.law (padic_cell_measurable h t)
    (fun x hx => hx.1) ?_
  filter_upwards [ae_restrict_mem ha] with q hq
  apply propext
  change (c q ∈ U ∧ padicResidue (padicNormalUnit (L (c q)).2) = t) ↔ _
  rw [and_iff_right (h.image q hq),h.left q hq,Units.ext_iff]
  change PadicInt.toZMod (padicNormalUnit q.2 : ℤ_[p]) = _ ↔ _
  rw [padic_normal_unit_eq hq]
  rfl

omit [SFinite ν] in
theorem padic_chart_mass (h : PadicChart μ U ν σ c L) (t : (ZMod p)ˣ) :
    μ.real (padicCell U L t) = μ.real U / Fintype.card (ZMod p)ˣ := by
  rw [chart_mass_of_restriction h.param (padic_chart_fiber h t),
    chart_mass_of_restriction h.param h.law]
  exact padic_prod_unit_fiber_measureReal ν σ t

theorem padic_chart_shift (h : PadicChart μ U ν σ c L) {m : ℕ} (hm : 1 < m)
    (t : (ZMod p)ˣ) :
    MeasurePreserving (fun x => c ((L x).1, (L x).2 + (p : ℤ_[p]) ^ (m - 1)))
      (μ.restrict (padicCell U L t)) (μ.restrict (padicCell U L t)) := by
  refine chart_transport h.param h.coord (padic_chart_fiber h t) ?_
    (padic_prod_shift_preserving ν σ hm (t : ZMod p))
  filter_upwards [ae_restrict_mem ((padic_fiber_measurable (t : ZMod p)).preimage
    (measurable_snd (α := Y)))] with q hq
  exact h.left q ((show PadicInt.toZMod q.2 = (t : ZMod p) from hq).trans_ne t.ne_zero)

end Manin
