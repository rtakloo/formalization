import Manin.ZeroPolynomial
import Manin.BoundaryCharts

/-! §6. Polynomial equations on a compact boundary give a local null set
when the full measures in open charts are dominated by product Haar measure. -/

namespace Manin

open MeasureTheory Set

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] {ν : Measure Y}
    {K : Type*} [NontriviallyNormedField K] [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K] [LocallyCompactSpace K] (μ : Measure K) [μ.IsAddHaarMeasure]
    {ι : Type*} {O : Set Y} {U : ι → Set Y} {d : ι → ℕ} {p : ∀ i, Y → Fin (d i) → K}
    (hO : IsOpen O) (hopen : ∀ i, IsOpen (U i)) (hcover : Oᶜ ⊆ ⋃ i, U i)
    (hmeas : ∀ i, AEMeasurable (p i) (ν.restrict (U i)))
    (hac : ∀ i, (ν.restrict (U i)).map (p i) ≪ Measure.pi (fun _ : Fin (d i) => μ))

include hO hopen hcover hmeas hac

theorem boundary_polynomial_charts_null
    (hpoly : ∀ i, ∃ F : MvPolynomial (Fin (d i)) K, F ≠ 0 ∧
      ∀ x ∈ Oᶜ ∩ U i, MvPolynomial.eval (p i x) F = 0) :
    ν Oᶜ = 0 := by
  choose F hF heval using hpoly
  exact boundary_compact_charts_null
    (N := fun i => {x | MvPolynomial.eval x (F i) = 0})
    hO.isClosed_compl.isCompact hopen hcover hmeas hac
    (fun i x hx => heval i x hx) (fun i => measure_zero_mvPolynomial μ (hF i))

theorem peyreProbability_polynomial_charts_null
    (hpoly : ∀ i, ∃ F : MvPolynomial (Fin (d i)) K, F ≠ 0 ∧
      ∀ x ∈ Oᶜ ∩ U i, MvPolynomial.eval (p i x) F = 0) :
    peyreProbability ν Oᶜ = 0 :=
  peyreProbability_null (boundary_polynomial_charts_null μ hO hopen hcover hmeas hac hpoly)

/-- A rational equation need only hold where its denominator is nonzero.
The product of numerator and denominator also covers the exceptional locus. -/
theorem boundary_rational_charts_null {f : ι → Y → K}
    (hvanish : ∀ i, ∀ x ∈ Oᶜ ∩ U i, f i x = 0)
    (hrat : ∀ i, ∃ F G : MvPolynomial (Fin (d i)) K, F ≠ 0 ∧ G ≠ 0 ∧
      ∀ x ∈ U i, MvPolynomial.eval (p i x) G ≠ 0 →
        f i x = MvPolynomial.eval (p i x) F / MvPolynomial.eval (p i x) G) :
    ν Oᶜ = 0 := by
  refine boundary_polynomial_charts_null μ hO hopen hcover hmeas hac fun i => ?_
  obtain ⟨F, G, hF, hG, he⟩ := hrat i
  refine ⟨F * G, mul_ne_zero hF hG, fun x hx => ?_⟩
  rw [map_mul]
  by_cases hg : MvPolynomial.eval (p i x) G = 0
  · rw [hg, mul_zero]
  have hz := hvanish i x hx
  rw [he x hx.2 hg] at hz
  rw [(div_eq_zero_iff.mp hz).resolve_right hg, zero_mul]

end Manin
