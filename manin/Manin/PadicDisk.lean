import Manin.PadicJacobian
import Manin.PadicUnscale
import Manin.PadicDiskLaw
import Manin.PadicChart

/-! Lemma 6.2. Start on a full or punctured reduction fiber with unscaled
normal coordinate, then take its first-contact part. -/
namespace Manin
open MeasureTheory Set
open scoped ENNReal

variable {p : ℕ} [Fact p.Prime] {Y D : Type*} [MeasurableSpace Y] [MeasurableSpace D]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] {μ : Measure D} {A : Set D}
    {ν : Measure Y} {σ : Measure ℤ_[p]} {c : Y × ℤ_[p] → D} {L : D → Y × ℤ_[p]}

structure PadicDisk (μ : Measure D) (A : Set D) (ν : Measure Y) (σ : Measure ℤ_[p])
    (c : Y × ℤ_[p] → D) (L : D → Y × ℤ_[p]) (S : Set ℤ_[p]) : Prop where
  contains : padicOrderOne p ⊆ S
  cell : MeasurableSet A
  param : Measurable c
  coord : Measurable L
  image : ∀ q, q.2 ∈ S → c q ∈ A
  left : ∀ q, q.2 ∈ S → L (c q) = q
  law : (ν.prod (σ.restrict S)).map c = μ.restrict A

def padicContact (A : Set D) (L : D → Y × ℤ_[p]) : Set D :=
  {x ∈ A | (L x).2 ∈ padicOrderOne p}

omit [MeasurableSpace D] [MeasurableSpace Y] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] in
theorem padic_contact_unit {x : ℤ_[p]} (h : x ∈ padicOrderOne p) :
    PadicInt.toZMod (padicUnscale p x) ≠ 0 ∧ p * padicUnscale p x = x := by
  rw [← padicOrderOne_image p] at h
  obtain ⟨w,hw,rfl⟩ := h
  rw [padicUnscale_mul]
  exact ⟨hw,rfl⟩

theorem padic_disk_to_chart [IsFiniteMeasure ν] [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
    {S : Set ℤ_[p]} (h : PadicDisk μ A ν σ c L S) :
    PadicChart μ (padicContact A L) ((p : ℝ≥0∞)⁻¹ • ν) σ
      (c ∘ Prod.map id (fun w : ℤ_[p] => p * w)) (Prod.map id (padicUnscale p) ∘ L) := by
  have hs (q : Y × ℤ_[p]) (hq : PadicInt.toZMod q.2 ≠ 0) :
      (p : ℤ_[p]) * q.2 ∈ padicOrderOne p := by
    change q.2 ∈ (fun w : ℤ_[p] => p * w) ⁻¹' padicOrderOne p
    rw [padicOrderOne_preimage]
    exact hq
  refine ⟨h.cell.inter ((padicOrderOne_measurable p).preimage h.coord.snd),
    h.param.comp (measurable_id.prodMap (padic_scale_embedding p).measurable),
    (measurable_id.prodMap (padicUnscale_measurable p)).comp h.coord,
    fun _ hx => (padic_contact_unit hx.2).1, ?_, ?_,
    padic_scale_law σ ν h.param (padic_disk_law_of_subset h.contains
      h.param h.coord h.cell h.image h.left h.law)⟩
  · intro q hq
    refine ⟨h.image (q.1,p * q.2) (h.contains (hs q hq)),?_⟩
    change (L (c (q.1,p * q.2))).2 ∈ padicOrderOne p
    rw [h.left (q.1,p * q.2) (h.contains (hs q hq))]
    exact hs q hq
  · intro q hq
    change Prod.map id (padicUnscale p) (L (c (q.1,p * q.2))) = q
    rw [h.left (q.1,p * q.2) (h.contains (hs q hq))]
    simp [padicUnscale_mul]

end Manin
