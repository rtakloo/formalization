import Manin.PadicDisk
import Manin.PadicCentered

/-! Lemmas 6.2 and 6.3. Start with a centered residue disk,
then restrict the local pole expression to first contact. -/
namespace Manin
open MeasureTheory

variable {p d m : ℕ} [Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    {D : Type*} [MeasurableSpace D] {μ : Measure D} {A : Set D}
    {c : PadicTangents p d × ℤ_[p] → D} {L : D → PadicTangents p d × ℤ_[p]}
    {f : D → ℚ_[p]} {good : Prop}

noncomputable def padicTangentMeasure (σ : Measure ℤ_[p]) (d : ℕ) :
    Measure (PadicTangents p d) :=
  Measure.pi (fun _ : Fin (d - 1) => σ.comap (Subtype.val : PadicZeroFiber p → ℤ_[p]))

theorem padic_raw_of_disk {S : Set ℤ_[p]} (hd : 1 ≤ d)
    (h : PadicDisk μ A (padicTangentMeasure (padicHaar p) d) (padicHaar p) c L S)
    (hb : good → ∃ (B : PadicTangents p d → ℤ_[p] → ℤ_[p]) (a : ZMod p), a ≠ 0 ∧
      (∀ y, PadicNumerator (B y)) ∧ (∀ y, PadicInt.toZMod (B y 0) = a) ∧
      ∀ x ∈ padicContact A L, f x =
        (B (L x).1 (L x).2 : ℚ_[p]) / ((L x).2 : ℚ_[p]) ^ m) :
    PadicRaw (padicHaar p) μ f m d (padicContact A L) good := by
  haveI := padic_haar_addHaar p
  haveI := padic_haar_probability p
  haveI : IsFiniteMeasure (padicTangentMeasure (padicHaar p) d) := by
    unfold padicTangentMeasure
    infer_instance
  refine padic_raw_of_centered hd (padic_disk_to_chart h) ?_
  intro hg
  obtain ⟨B,a,ha,hnum,h0,hf⟩ := hb hg
  refine ⟨B,a,ha,hnum,h0,?_⟩
  intro x hx
  have he := (padic_contact_unit hx.2).2
  change f x = (B (L x).1 (p * padicUnscale p (L x).2) : ℚ_[p]) /
    ((p : ℚ_[p]) * (padicUnscale p (L x).2 : ℚ_[p])) ^ m
  have he' : (p : ℚ_[p]) * (padicUnscale p (L x).2 : ℚ_[p]) = ((L x).2 : ℚ_[p]) := by
    simpa only [PadicInt.coe_mul, PadicInt.coe_natCast] using congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) he
  rw [he,he',hf x hx]

end Manin
