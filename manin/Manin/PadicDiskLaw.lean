import Manin.PadicOrder
import Mathlib.MeasureTheory.Measure.Prod

/-! Lemma 6.2. Restrict a product chart on a normal domain to the
normal coordinates of order one. -/

namespace Manin

open MeasureTheory Set

variable {p : ℕ} [Fact p.Prime] {Y D : Type*} [MeasurableSpace Y] [MeasurableSpace D]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] {ν : Measure Y} {σ : Measure ℤ_[p]}
    [SFinite σ] {μ : Measure D} {A : Set D} {c : Y × ℤ_[p] → D} {L : D → Y × ℤ_[p]}

/-- The inverse coordinate identity is required only on the original disk.
The transverse measure is arbitrary. -/
theorem padic_disk_law_of_subset {S : Set ℤ_[p]} (hsub : padicOrderOne p ⊆ S)
    (hc : Measurable c) (hl : Measurable L) (ha : MeasurableSet A)
    (hi : ∀ q, q.2 ∈ S → c q ∈ A)
    (he : ∀ q, q.2 ∈ S → L (c q) = q)
    (h : (ν.prod (σ.restrict S)).map c = μ.restrict A) :
    (ν.prod (σ.restrict (padicOrderOne p))).map c =
      μ.restrict {x ∈ A | (L x).2 ∈ padicOrderOne p} := by
  let T := {x ∈ A | (L x).2 ∈ padicOrderOne p}
  have ht : MeasurableSet T := ha.inter ((padicOrderOne_measurable p).preimage hl.snd)
  have hs : T ⊆ A := fun _ hx => hx.1
  rw [← Measure.restrict_restrict_of_subset hs, ← h, Measure.restrict_map hc ht]
  congr 1
  ext s hsm
  have hm := hsm.inter (ht.preimage hc)
  rw [Measure.restrict_apply hsm, Measure.prod_apply hsm, Measure.prod_apply hm]
  refine lintegral_congr fun y => ?_
  rw [Measure.restrict_apply (measurable_prodMk_left hsm),
    Measure.restrict_apply (measurable_prodMk_left hm)]
  congr 1
  ext z
  change ((y,z) ∈ s ∧ z ∈ padicOrderOne p) ↔
    (((y,z) ∈ s ∧ c (y,z) ∈ A ∧ (L (c (y,z))).2 ∈ padicOrderOne p) ∧ z ∈ S)
  constructor
  · rintro ⟨hys, hz⟩
    exact ⟨⟨hys, hi _ (hsub hz), by rw [he _ (hsub hz)]; exact hz⟩, hsub hz⟩
  · rintro ⟨⟨hys, _, ho⟩, hz⟩
    rw [he _ hz] at ho
    exact ⟨hys, ho⟩

/-- Specialization to the zero residue disk. -/
theorem padic_disk_law (hc : Measurable c) (hl : Measurable L) (ha : MeasurableSet A)
    (hi : ∀ q, PadicInt.toZMod q.2 = 0 → c q ∈ A)
    (he : ∀ q, PadicInt.toZMod q.2 = 0 → L (c q) = q)
    (h : (ν.prod (σ.restrict {x | PadicInt.toZMod x = 0})).map c = μ.restrict A) :
    (ν.prod (σ.restrict (padicOrderOne p))).map c =
      μ.restrict {x ∈ A | (L x).2 ∈ padicOrderOne p} := by
  exact padic_disk_law_of_subset (S := {x | PadicInt.toZMod x = 0})
    (fun _ hx => hx.1) hc hl ha hi he h

end Manin
