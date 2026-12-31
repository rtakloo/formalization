import Manin.PadicDiskRaw
import Manin.PadicPhase
import Manin.PadicTube

/-! Corollary 6.4. Construct the residue input on the open group from
the unscaled metric charts of the chosen geometric component. -/
namespace Manin
open MeasureTheory

variable {p m d : ℕ} [Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    {X G Z : Type*} [TopologicalSpace X] [Group G] [MeasurableSpace G]
    [TopologicalSpace G] [OpensMeasurableSpace G]
    {T : G → C(X,X)} {R : Z → X → X} {χ : Z → ℂ} {l : Set (X → X)}
    {θ : AddChar ℚ_[p] ℂ} {f : G → ℚ_[p]} {ω : Measure G} {U : Set G}
    {P : Type} [Fintype P] {A : P → Set G} {S : P → Set ℤ_[p]}
    {c : P → PadicTangents p d × ℤ_[p] → G} {L : P → G → PadicTangents p d × ℤ_[p]}

theorem nil_residue_of_disks (E : Finset P) (hd : 1 ≤ d) (hm : 0 < m) (hlt : m < p)
    (hθ : ∀ x, θ x = 1 ↔ ‖x‖ ≤ 1) (hf : Continuous f)
    (hl : NilLayerAt T R χ l θ f (PadicInt.subring p).toAddSubgroup)
    (hU : U = ⋃ i, padicContact (A i) (L i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (h : ∀ i, PadicDisk ω (A i) (padicTangentMeasure (padicHaar p) d)
      (padicHaar p) (c i) (L i) (S i))
    (hb : ∀ i ∉ E, ∃ (B : PadicTangents p d → ℤ_[p] → ℤ_[p]) (a : ZMod p), a ≠ 0 ∧
      (∀ y, PadicNumerator (B y)) ∧ (∀ y, PadicInt.toZMod (B y 0) = a) ∧
      ∀ x ∈ padicContact (A i) (L i), f x =
        (B (L i x).1 (L i x).2 : ℚ_[p]) / ((L i x).2 : ℚ_[p]) ^ m) :
    NilResidue T R χ l ω U d m p (Fintype.card P) E.card := by
  haveI := padic_haar_addHaar p
  haveI := padic_haar_probability p
  refine nil_residue_of_raw (σ := padicHaar p) E (fun i => padicContact (A i) (L i))
    hm hlt hθ (padic_phase_norm hθ) hl hU ?_ (padic_phase_integrable hθ hf ω U)
      (fun i => padic_raw_of_disk hd (h i) (hb i))
  exact fun _ _ hij => (hdis hij).mono (fun _ hx => hx.1) (fun _ hx => hx.1)

end Manin
