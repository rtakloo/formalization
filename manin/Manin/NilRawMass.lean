import Manin.NilNorm
import Manin.NonIntegral

/-! §6. The good-place presentation for the empty support already controls
the total raw mass over any family of split places. -/
namespace Manin
open MeasureTheory Set Filter Asymptotics

variable {K : Type} [Field K] [NumberField K] {I T : Type} [Fintype I] [DecidableEq I] [Fintype T]
    (F : I → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    {X : NilPlace K T → Type} [∀ v, MeasurableSpace (X v)]
    {Y : NilPlace K T → Type*} {D : Type*} [MeasurableSpace D]
    {ρ : I → ℝ} {m : ∀ v, Measure (X v)} [∀ v, IsFiniteMeasure (m v)] {η : ∀ v, X v → Y v}
    {w : ∀ v, X v → I → ℝ} {ν : Measure D} {u : D → I → ℝ}
    {y : D → (∀ v, Y v)}

theorem nil_raw_mass_of_presentation (hw : ∀ v, Measurable (w v))
    (h : NilPresentation F ρ m η w ν u y ∅) (P : Set (NilPlace K T)) :
    (fun v : P => (m v).real univ - 1) =O[cofinite] (fun v : P => (nilNorm v.val)⁻¹) := by
  obtain ⟨S,V,hV,hcov,R,hp,hR,hg,p,hc,_⟩ := h
  let e := nilPlaceEquiv T hV hcov
  have hu := fun n => hw (e (.inr n))
  have he := (localInputs_of_placeData F hcov (fun _ => .trivial) hV
    (fun _ => True.intro) hu (fun _ => measurable_const) (fun _ _ => norm_one) hg).2.2.2.1
  exact nil_error_of_listing hV hcov (a := fun v => (m v).real univ - 1)
    (total_mass_of_localEstimate F hcov hu he) P

end Manin
