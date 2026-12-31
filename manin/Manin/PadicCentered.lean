import Manin.PadicHaar
import Manin.PadicTransverse
import Manin.PadicRaw

/-! Lemmas 6.2 and 6.3. The chart domain uses actual centered transverse
coordinates and the normal additive Haar probability. -/
namespace Manin
open MeasureTheory

variable {p m d : ℕ} [Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    {D : Type*} [MeasurableSpace D] {μ : Measure D} {f : D → ℚ_[p]} {U : Set D}
    {good : Prop}

abbrev PadicTangents (p d : ℕ) [Fact p.Prime] := Fin (d - 1) → PadicZeroFiber p

theorem padic_raw_of_centered (hd : 1 ≤ d)
    {c : PadicTangents p d × ℤ_[p] → D} {L : D → PadicTangents p d × ℤ_[p]}
    (h : PadicChart μ U (padicTransverse (padicHaar p) d) (padicHaar p) c L)
    (hb : good → ∃ (B : PadicTangents p d → ℤ_[p] → ℤ_[p]) (a : ZMod p), a ≠ 0 ∧
      (∀ y, PadicNumerator (B y)) ∧ (∀ y, PadicInt.toZMod (B y 0) = a) ∧
      ∀ x ∈ U, f x =
        (B (L x).1 (p * (L x).2) : ℚ_[p]) / ((p : ℚ_[p]) * ((L x).2 : ℚ_[p])) ^ m) :
    PadicRaw (padicHaar p) μ f m d U good := by
  haveI := padic_haar_addHaar p
  haveI := padic_haar_probability p
  exact ⟨PadicTangents p d,inferInstance,_,c,L,padicTransverse_sFinite (padicHaar p) d,
    padicTransverse_mass (padicHaar p) hd,h,hb⟩

end Manin
