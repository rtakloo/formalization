import Manin.RestrictedMeasure
import Mathlib.MeasureTheory.Constructions.Projective

/-! The finite marginals on the increasing reference cylinders determine
the entire measure, even if it has infinite mass on the whole space. -/
namespace Manin
open MeasureTheory Set Filter
open scoped ENNReal

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] {S : ∀ i, Set (X i)}

def bigStage (S : ∀ i, Set (X i)) (n : ℕ) : Set ↥(restrictedSpace S) :=
  referenceCylinder (fun i x => x.val i) S n

def bigPrefix (S : ∀ i, Set (X i)) (n : ℕ) (x : ↥(restrictedSpace S)) (i : Fin n) :
    X i := x.val i

theorem big_prefix_meas (S : ∀ i, Set (X i)) (n : ℕ) : Measurable (bigPrefix S n) :=
  measurable_pi_lambda _ fun i => (measurable_pi_apply i.val).comp measurable_subtype_coe

theorem big_stage_meas (hS : ∀ i, MeasurableSet (S i)) (n : ℕ) :
    MeasurableSet (bigStage S n) :=
  measurableSet_referenceCylinder (fun i => (measurable_pi_apply i).comp measurable_subtype_coe) hS n

variable {m m' : Measure ↥(restrictedSpace S)}

theorem big_prefix_restrict (hS : ∀ i, MeasurableSet (S i))
    (hm : ∀ n, (m.restrict (bigStage S n)).map (bigPrefix S n) =
      (m'.restrict (bigStage S n)).map (bigPrefix S n)) {n k : ℕ} (hn : n ≤ k) :
    (m.restrict (bigStage S n)).map (bigPrefix S k) =
      (m'.restrict (bigStage S n)).map (bigPrefix S k) := by
  let U : Set (∀ i : Fin k, X i) := {w | ∀ i : Fin k, n ≤ i.val → w i ∈ S i}
  have hu : MeasurableSet U := by
    have he : U = ⋂ i : Fin k, ⋂ (_ : n ≤ i.val), (fun w : ∀ j : Fin k, X j => w i) ⁻¹' S i := by
      ext w
      simp only [U,mem_setOf_eq,mem_iInter,mem_preimage]
    rw [he]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurable_pi_apply i (hS i)
  have hstage : bigStage S n = (bigPrefix S k ⁻¹' U) ∩ bigStage S k := by
    ext x
    exact ⟨fun h => ⟨fun i hi => h i hi,fun i hi => h i (hn.trans hi)⟩,
      fun h i hi => if hk : i < k then h.1 ⟨i,hk⟩ hi else h.2 i (le_of_not_gt hk)⟩
  have h := congrArg (fun ν => Measure.restrict ν U) (hm k)
  dsimp only at h
  rwa [Measure.restrict_map (big_prefix_meas S k) hu,
    Measure.restrict_map (big_prefix_meas S k) hu,
    Measure.restrict_restrict ((big_prefix_meas S k) hu),
    Measure.restrict_restrict ((big_prefix_meas S k) hu),← hstage] at h

theorem big_prefix_unique (hS : ∀ i, MeasurableSet (S i))
    (hf : ∀ n, IsFiniteMeasure ((m.restrict (bigStage S n)).map (bigPrefix S n)))
    (hm : ∀ n, (m.restrict (bigStage S n)).map (bigPrefix S n) =
      (m'.restrict (bigStage S n)).map (bigPrefix S n)) : m = m' := by
  have hall : (⋃ n, bigStage S n) = univ :=
    iUnion_referenceCylinder (p := fun i (x : ↥(restrictedSpace S)) => x.val i)
      (fun x => x.property)
  suffices h : ∀ n, m.restrict (bigStage S n) = m'.restrict (bigStage S n) by
    simpa only [hall,Measure.restrict_univ] using Measure.restrict_iUnion_congr.mpr h
  intro n
  let c := ((↑) : ↥(restrictedSpace S) → (∀ i, X i))
  have hc : MeasurableEmbedding c := MeasurableEmbedding.subtype_coe (measurableSet_restrictedSpace hS)
  letI : IsFiniteMeasure (m.restrict (bigStage S n)) := by
    constructor
    haveI := hf n
    have h := measure_lt_top ((m.restrict (bigStage S n)).map (bigPrefix S n)) univ
    rwa [Measure.map_apply (big_prefix_meas S n) MeasurableSet.univ,preimage_univ] at h
  let P := fun t : Finset ℕ => ((m.restrict (bigStage S n)).map c).map t.restrict
  have h1 : IsProjectiveLimit ((m.restrict (bigStage S n)).map c) P := fun _ => rfl
  have h2 : IsProjectiveLimit ((m'.restrict (bigStage S n)).map c) P := by
    intro t
    let k := max n (t.sup id + 1)
    have hlt (i : t) : i.val < k := Nat.lt_of_lt_of_le
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)) (le_max_right _ _)
    let f := fun (z : ∀ i : Fin k, X i) (i : t) => z ⟨i.val,hlt i⟩
    have hfm : Measurable f := measurable_pi_lambda _ fun i => measurable_pi_apply (⟨i.val,hlt i⟩ : Fin k)
    have htm : Measurable (t.restrict (π := X)) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply i.val
    have h := congrArg (fun ν => Measure.map f ν)
      (big_prefix_restrict hS hm (show n ≤ k from le_max_left _ _))
    dsimp only at h
    rw [Measure.map_map hfm (big_prefix_meas S k), Measure.map_map hfm (big_prefix_meas S k)] at h
    unfold P
    rw [Measure.map_map htm hc.measurable, Measure.map_map htm hc.measurable]
    exact h.symm
  haveI : ∀ t, IsFiniteMeasure (P t) := fun t => by unfold P; infer_instance
  have h := congrArg (Measure.comap c) (h1.unique h2)
  rwa [hc.comap_map,hc.comap_map] at h

end Manin
