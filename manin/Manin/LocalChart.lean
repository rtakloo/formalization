import Manin.LocalMass
import Manin.ChartTransport
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Lemma 6.2. Start from the local coordinate expression on the
whole residue fiber. Membership in the tube only tests the normal
parameter modulo the square. -/
namespace Manin
open MeasureTheory Set
open scoped ENNReal

variable {O k X : Type*} [CommRing O] [MeasurableSpace O] [Field k] [MeasurableSpace X]
    {r : O →+* k} {π : O} {d : ℕ} {μ : Measure X} {A T : Set X}

def localDiskDomain (r : O →+* k) (d : ℕ) : Set ((Fin (d - 1) → O) × O) :=
  (univ.pi fun _ => {x | r x = 0}) ×ˢ {x | r x = 0}

noncomputable def localDiskMeasure (σ : Measure O) (r : O →+* k) (d : ℕ) :
    Measure ((Fin (d - 1) → O) × O) :=
  ((Measure.pi fun _ : Fin (d - 1) => σ).prod σ).restrict (localDiskDomain r d)

variable {σ : Measure O} [IsFiniteMeasure σ]

theorem local_contact_restrict (hk : ∀ x, r x = 0 ↔ π ∣ x)
    (hm2 : MeasurableSet {x | π ^ 2 ∣ x}) :
    (localDiskMeasure σ r d).restrict {q | ¬ π ^ 2 ∣ q.2} =
      localContactMeasure σ r π d := by
  have h : {q : (Fin (d - 1) → O) × O | ¬ π ^ 2 ∣ q.2} =
      (univ : Set (Fin (d - 1) → O)) ×ˢ {x | ¬ π ^ 2 ∣ x} := by ext q; simp
  rw [localDiskMeasure,localDiskDomain,← Measure.prod_restrict,Measure.restrict_pi_pi,
    h,← Measure.prod_restrict,Measure.restrict_univ,localContactMeasure]
  congr 1
  have hs : {x | r x = 0} = {x | π ∣ x} := Set.ext fun x => hk x
  rw [hs]
  ext s hm
  rw [Measure.restrict_apply hm]
  have he : (s ∩ {x | ¬ π ^ 2 ∣ x}) ∩ {x | π ∣ x} = s ∩ {x | π ∣ x ∧ ¬ π ^ 2 ∣ x} := by
    ext x
    simp [and_assoc,and_left_comm,and_comm]
  rw [Measure.restrict_apply,he,Measure.restrict_apply hm]
  exact hm.inter hm2.compl

theorem local_contact_map (hm : MeasurableSet {x | r x = 0})
    (hk : ∀ x, r x = 0 ↔ π ∣ x) (hm2 : MeasurableSet {x | π ^ 2 ∣ x})
    {c : (Fin (d - 1) → O) × O → X} {a : (Fin (d - 1) → O) × O → ℝ≥0∞}
    (hc : Measurable c) (hT : MeasurableSet T) (hs : T ⊆ A)
    (hμ : ((localDiskMeasure σ r d).withDensity a).map c = μ.restrict A)
    (ha : ∀ q ∈ localDiskDomain r d, a q = 1)
    (ht : ∀ q ∈ localDiskDomain r d, c q ∈ T ↔ ¬ π ^ 2 ∣ q.2) :
    (localContactMeasure σ r π d).map c = μ.restrict T := by
  have hd : MeasurableSet (localDiskDomain r d) :=
    (MeasurableSet.univ_pi fun _ => hm).prod hm
  have hf : ∀ᵐ q ∂localDiskMeasure σ r d, q ∈ localDiskDomain r d := ae_restrict_mem hd
  have he : a =ᵐ[localDiskMeasure σ r d] 1 := hf.mono ha
  rw [withDensity_congr_ae he,withDensity_one] at hμ
  rw [← local_contact_restrict hk hm2]
  exact chart_map_restrict_subset hc hμ hT hs (hf.mono fun q hq => propext (ht q hq))

end Manin
