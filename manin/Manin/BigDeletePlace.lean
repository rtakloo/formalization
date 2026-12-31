import Manin.BigDeleteCoordinate
import Manin.BigTailPlace

/-! Theorem 10.1. Construct the law with one place deleted using
the logarithmic height vector on the remaining coordinates. -/
namespace Manin
open MeasureTheory Set

variable {K A : Type} [Field K] [NumberField K] [Fintype A]
    {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J] {ℓ κ : J → ℝ}
    {F : ↥(bigCritical ℓ κ) → Type} [∀ j, Field (F j)] [∀ j, NumberField (F j)]
    [∀ j, Algebra K (F j)] {X : NilPlace K A → Type} [∀ i, Group (X i)]
    [∀ i, TopologicalSpace (X i)] [∀ i, IsTopologicalGroup (X i)]
    [∀ i, SecondCountableTopology (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {dx P : ∀ i, Measure (X i)} [∀ i, (dx i).IsMulLeftInvariant] [∀ i, SigmaFinite (dx i)]
    {D : Type*} [MeasurableSpace D] {μ : Measure D} {w : D → J → ℝ}
    {u : ∀ i, X i → J → ℝ} {r : ∀ i, D → X i} {H : D → ℝ}
    (d : BigPlaceData ℓ κ F dx P u μ w H r)

omit [∀ i, IsTopologicalGroup (X i)] [∀ i, SecondCountableTopology (X i)]
    [∀ i, BorelSpace (X i)] [∀ i, (dx i).IsMulLeftInvariant] [∀ i, SigmaFinite (dx i)] in
include d in
theorem big_deleted_height (v : NilPlace K A) (g : D) :
    H g = Real.exp (∑ j, ℓ j * u v (r v g) j) *
      Real.exp (∑ j, ℓ j * (w g - u v (r v g)) j) := by
  rw [← Real.exp_add,← Finset.sum_add_distrib,← Real.exp_log (d.pos g),d.height g]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [Pi.sub_apply]; ring

noncomputable def big_deleted_place (v : NilPlace K A)
    {M : Subgroup (X v)} [MeasurableSpace (BigQuotient M)] (b : BigIntegralBase κ M)
    {Y : Type*} {π : D → Y} {U : Set Y} {p : ℝ}
    (hℓ : ∀ j, 0 < ℓ j) (he : dx v = b.dg) (hu : u v = b.u)
    (hπ : ∀ g, π g ∈ U ↔ bigProjection M (r v g) ∈ b.U)
    (hw : bigTailMass ℓ κ b ≤ p) :
    BigPlace μ (bigBall H) (π ⁻¹' Uᶜ) (bigA ℓ κ) p := by
  let a : D → X v × (J → ℝ) := fun g => (r v g,w g - u v (r v g))
  have ha : Measurable a := (d.coord v).prodMk (d.vector.sub ((d.localMeas v).comp (d.coord v)))
  let ν := (big_delete_at d v).choose
  haveI : SFinite ν := (big_delete_at d v).choose_spec.1
  have hν : μ.map a = b.dg.prod ν := by
    rw [← he]
    exact (big_delete_at d v).choose_spec.2
  let h := fun x : J → ℝ => Real.exp (∑ j, ℓ j * x j)
  have hh : Measurable h := (show Continuous h by unfold h; fun_prop).measurable
  refine big_tail_place ℓ κ b hℓ ha hν hh ?_ hπ hw
  intro g
  rw [← hu]
  exact big_deleted_height d v g

end Manin
