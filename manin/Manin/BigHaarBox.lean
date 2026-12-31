import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Constructions.Pi

/-! §11. Haar normalization on finite products at intermediate stages.
An open reference set of positive finite measure supplies local
finiteness by left translation, and hence sigma finiteness. -/

namespace Manin
open MeasureTheory Set
open scoped ENNReal

section
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

theorem big_haar_box_sigmaFinite (τ : Measure G) [τ.IsMulLeftInvariant]
    {B : Set G} (ho : IsOpen B) (h0 : τ B ≠ 0) (hf : τ B ≠ ∞) :
    SigmaFinite τ := by
  obtain ⟨b,hb⟩ := nonempty_of_measure_ne_zero h0
  haveI : IsLocallyFiniteMeasure τ := by
    constructor
    intro x
    have hx : (b * x⁻¹) * x ∈ B := by rwa [inv_mul_cancel_right]
    refine ⟨(fun g => (b * x⁻¹) * g) ⁻¹' B,
      (ho.preimage ((continuous_const (y := b * x⁻¹)).mul continuous_id)).mem_nhds hx,?_⟩
    rw [measure_preimage_mul]
    exact hf.lt_top
  infer_instance

theorem big_haar_box (τ ν : Measure G) [τ.IsMulLeftInvariant] [ν.IsMulLeftInvariant]
    {B : Set G} (ho : IsOpen B) (h0 : ν B ≠ 0) (hf : ν B ≠ ∞)
    (he : τ B = ν B) : τ = ν := by
  letI := big_haar_box_sigmaFinite τ ho (he.trans_ne h0) (he.trans_ne hf)
  letI := big_haar_box_sigmaFinite ν ho h0 hf
  have h := measure_eq_div_smul τ ν h0 hf
  rwa [he,ENNReal.div_self h0 hf,one_smul] at h

end

theorem big_haar_box_pi {I : Type*} [Fintype I] {G : I → Type*}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    [∀ i, SecondCountableTopology (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
    (τ : Measure (∀ i, G i)) [τ.IsMulLeftInvariant]
    (dg : ∀ i, Measure (G i)) [∀ i, (dg i).IsMulLeftInvariant]
    {U : ∀ i, Set (G i)} (ho : ∀ i, IsOpen (U i)) (hm : ∀ i, dg i (U i) = 1)
    (ht : τ (Set.pi univ U) = 1) : τ = Measure.pi dg := by
  haveI hσ : ∀ i, SigmaFinite (dg i) := fun i =>
    big_haar_box_sigmaFinite (dg i) (ho i) ((hm i).trans_ne one_ne_zero)
      ((hm i).trans_ne ENNReal.one_ne_top)
  have hp : Measure.pi dg (Set.pi univ U) = 1 := by
    rw [Measure.pi_pi]
    exact Finset.prod_eq_one fun i _ => hm i
  exact big_haar_box τ (Measure.pi dg) (isOpen_set_pi (s := U) finite_univ fun i _ => ho i)
    (hp.trans_ne one_ne_zero) (hp.trans_ne ENNReal.one_ne_top) (ht.trans hp.symm)

end Manin
