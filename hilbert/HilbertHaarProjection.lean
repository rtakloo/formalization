import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Prod

/-! A restricted-product cylinder is an additive subgroup. Translation
by lifts proves invariance of its projected measure, and one open window
determines the normalization by uniqueness of invariant measures. -/
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory
open scoped ENNReal

theorem haar_projection {A B : Type} [AddCommGroup A] [MeasurableSpace A] [MeasurableAdd A]
    [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
    [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
    (μ : Measure A) [μ.IsAddLeftInvariant] (ν : Measure B) [ν.IsAddLeftInvariant] [SigmaFinite ν]
    (s : AddSubgroup A) (p : A →+ B) (hp : Measurable p)
    (lift : ∀ y, ∃ x ∈ s, p x = y)
    (W : Set B) (ho : IsOpen W) (hne : W.Nonempty) (hz : ν W ≠ 0) (hf : ν W ≠ ∞)
    (hm : μ (p ⁻¹' W ∩ s) = ν W) :
    MeasurePreserving p (μ.restrict s) ν := by
  let ρ := (μ.restrict s).map p
  have ev (t : Set B) (ht : MeasurableSet t) : ρ t = μ (p ⁻¹' t ∩ s) := by
    unfold ρ
    rw [Measure.map_apply hp ht,Measure.restrict_apply (hp ht)]
  haveI : ρ.IsAddLeftInvariant := by
    constructor
    intro y
    obtain ⟨x,hx,rfl⟩ := lift y
    ext t ht
    have mt : Measurable (fun z => p x + z) := measurable_const.add measurable_id
    rw [Measure.map_apply mt ht,
      ev _ (mt ht),ev t ht,
      ← measure_preimage_add μ x (p ⁻¹' t ∩ s)]
    congr 1
    ext z
    simp only [Set.mem_preimage,Set.mem_inter_iff,map_add,SetLike.mem_coe]
    exact and_congr_right fun _ => (s.add_mem_cancel_left hx).symm
  have he := (ev W ho.measurableSet).trans hm
  haveI : IsLocallyFiniteMeasure ρ :=
    isLocallyFiniteMeasure_of_vaddInvariant B ho hne (show ρ W ≠ ∞ by rw [he]; exact hf)
  refine ⟨hp,?_⟩
  change ρ = ν
  rw [measure_eq_sub_vadd ρ ν hz hf,he,ENNReal.div_self hz hf,one_smul]

end QuadraticTwists.Hilbert.Hecke
