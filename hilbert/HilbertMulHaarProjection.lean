import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Prod

/-! Multiplicative counterpart of HilbertHaarProjection. Translation
by lifts proves invariance of its projected measure, and one open window
determines the normalization by uniqueness of invariant measures. -/
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory
open scoped ENNReal

theorem mul_haar_projection {A B : Type} [Group A] [MeasurableSpace A] [MeasurableMul A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
    (μ : Measure A) [μ.IsMulLeftInvariant] (ν : Measure B) [ν.IsMulLeftInvariant] [SigmaFinite ν]
    (s : Subgroup A) (p : A →* B) (hp : Measurable p)
    (lift : ∀ y, ∃ x ∈ s, p x = y)
    (W : Set B) (ho : IsOpen W) (hne : W.Nonempty) (hz : ν W ≠ 0) (hf : ν W ≠ ∞)
    (hm : μ (p ⁻¹' W ∩ s) = ν W) :
    MeasurePreserving p (μ.restrict s) ν := by
  let ρ := (μ.restrict s).map p
  have ev (t : Set B) (ht : MeasurableSet t) : ρ t = μ (p ⁻¹' t ∩ s) := by
    unfold ρ
    rw [Measure.map_apply hp ht,Measure.restrict_apply (hp ht)]
  haveI : ρ.IsMulLeftInvariant := by
    constructor
    intro y
    obtain ⟨x,hx,rfl⟩ := lift y
    ext t ht
    have mt : Measurable (fun z => p x * z) := measurable_const.mul measurable_id
    rw [Measure.map_apply mt ht,
      ev _ (mt ht),ev t ht,
      ← measure_preimage_mul μ x (p ⁻¹' t ∩ s)]
    congr 1
    ext z
    simp only [Set.mem_preimage,Set.mem_inter_iff,map_mul,SetLike.mem_coe]
    exact and_congr_right fun _ => (s.mul_mem_cancel_left hx).symm
  have he := (ev W ho.measurableSet).trans hm
  haveI : IsLocallyFiniteMeasure ρ :=
    isLocallyFiniteMeasure_of_smulInvariant B ho hne (show ρ W ≠ ∞ by rw [he]; exact hf)
  refine ⟨hp,?_⟩
  change ρ = ν
  rw [measure_eq_div_smul ρ ν hz hf,he,ENNReal.div_self hz hf,one_smul]

end QuadraticTwists.Hilbert.Hecke
