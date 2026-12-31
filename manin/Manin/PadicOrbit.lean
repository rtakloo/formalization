import Manin.PunctureHomeo
import Manin.PunctureMeasure
import Manin.PadicIntrinsic

/-! Lemma 6.3. Pass once from the full proper-model disk to the
punctured open orbit. This gives the measure, both coordinate maps,
continuity, and the evaluation identity on all group points. -/
namespace Manin
open MeasureTheory Set Topology
open scoped ENNReal

variable {p : ℕ} [Fact p.Prime] {Y G X : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    {μ : Measure X} {ω : Measure G} {V : Set X} {j : G → X}
    {ν : Measure Y} [SFinite ν] {σ : Measure ℤ_[p]} [SFinite σ]

set_option maxHeartbeats 900000 in
theorem padic_disk_on_orbit (hj : IsOpenEmbedding j) (hv : IsOpen V)
    (E : ↥((univ : Set Y) ×ˢ {x : ℤ_[p] | PadicInt.toZMod x = 0}) ≃ₜ ↥V) (h : ∀ q : ↥((univ : Set Y) ×ˢ {x : ℤ_[p] | PadicInt.toZMod x = 0}), (E q).val ∈ range j ↔ q.val.2 ≠ 0)
    (hm : ω.map j = μ.restrict (range j))
    (hlaw : ((ν.prod σ).comap (Subtype.val : ↥((univ : Set Y) ×ˢ {x : ℤ_[p] | PadicInt.toZMod x = 0}) → _)).map
      (fun q => (E q).val) = μ.restrict V) :
    ∃ (c : Y × ℤ_[p] → G) (l : G → Y × ℤ_[p]),
      PadicDisk ω (j ⁻¹' V) ν σ c l (padicPunctured p) ∧
      ContinuousOn c (univ ×ˢ padicOrderOne p) ∧ ContinuousOn l (j ⁻¹' V) ∧
      ∀ t ∈ j ⁻¹' V, ∃ q : ↥((univ : Set Y) ×ˢ {x : ℤ_[p] | PadicInt.toZMod x = 0}), q.val = l t ∧ (E q).val = j t ∧ q.val.2 ≠ 0 := by
  have h₀ : MeasurableSet {x : ℤ_[p] | PadicInt.toZMod x = 0} := by
    have he : {x : ℤ_[p] | PadicInt.toZMod x = 0} = {x : ℤ_[p] | ‖x‖ < 1} := by
      ext x
      simp only [mem_setOf_eq,padic_zero_iff_dvd,PadicInt.norm_lt_one_iff_dvd]
    rw [he]
    exact (isOpen_lt continuous_norm continuous_const).measurableSet
  have hs : ((univ : Set Y) ×ˢ padicPunctured p) ⊆ ((univ : Set Y) ×ˢ {x : ℤ_[p] | PadicInt.toZMod x = 0}) := fun _ hq => ⟨hq.1,hq.2.1⟩
  have hp : ∀ q : ↥((univ : Set Y) ×ˢ {x : ℤ_[p] | PadicInt.toZMod x = 0}), (E q).val ∈ range j ↔ q.val ∈ ((univ : Set Y) ×ˢ padicPunctured p) := by
    intro q
    exact (h q).trans ⟨fun hn => ⟨q.property.1,q.property.2,hn⟩,fun ht => ht.2.2⟩
  obtain ⟨J,hJ⟩ := puncture_homeo hj.isEmbedding E hs hp
  have hJm := puncture_measure hj.measurableEmbedding hv.measurableSet hs
    (MeasurableSet.univ.prod h₀) (MeasurableSet.univ.prod (padicPunctured_measurable p))
    (fun q => (E q).val) (fun q => (J q).val)
    (measurable_subtype_coe.comp E.measurable) (measurable_subtype_coe.comp J.measurable)
    hp hJ hm hlaw
  obtain ⟨c,l,hd,hc,hl,_,he,_⟩ := padic_disk_of_intrinsic (ρ := 1) (ν := ν) (σ := σ)
    (μ := ω) (hv.preimage hj.continuous) J (fun _ => rfl) (by rw [withDensity_one]; exact hJm)
  refine ⟨c,l,hd,hc,hl,?_⟩
  intro t ht
  let x : ↥(j ⁻¹' V) := ⟨t,ht⟩
  let q := J.symm x
  refine ⟨inclusion hs q,(he x).symm,?_,q.property.2.2⟩
  exact (hJ q).symm.trans (congrArg (fun y => j y.val) (J.apply_symm_apply x))

end Manin
