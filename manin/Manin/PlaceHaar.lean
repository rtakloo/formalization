import Manin.PlaceCompact
import Manin.PlaceReduction
import Manin.LocalHaar

/-! Lemma 6.2. Construct the compact local integer ring and its
additive Haar probability at any finite place of a number field. -/
namespace Manin
open IsDedekindDomain IsLocalRing MeasureTheory Set
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem place_integer_compact : CompactSpace (v.adicCompletionIntegers K) := by
  letI := placeResidueFintype v
  obtain ⟨π,_,hk⟩ := place_uniformizer v
  exact place_compact_of_residue v hk

theorem place_haar_contact [MeasurableSpace (v.adicCompletionIntegers K)]
    [BorelSpace (v.adicCompletionIntegers K)] :
    ∃ (σ : Measure (v.adicCompletionIntegers K)) (π : v.adicCompletionIntegers K),
      σ.IsAddHaarMeasure ∧ IsProbabilityMeasure σ ∧ π ≠ 0 ∧
      RingHom.ker (residue (v.adicCompletionIntegers K)) = Ideal.span {π} ∧
      Nat.card ((v.adicCompletionIntegers K) ⧸ Ideal.span {π ^ 2}) =
        Ideal.absNorm v.asIdeal ^ 2 ∧
      IsLocallyConstant (Ideal.Quotient.mk (Ideal.span {π ^ 2})) ∧
      σ.real {x | π ∣ x ∧ ¬ π ^ 2 ∣ x} =
        ((Ideal.absNorm v.asIdeal : ℝ) - 1) / (Ideal.absNorm v.asIdeal : ℝ) ^ 2 ∧
      ∀ d : ℕ, 1 ≤ d →
        (localContactMeasure σ (residue (v.adicCompletionIntegers K)) π d).real univ =
          ((Ideal.absNorm v.asIdeal : ℝ) - 1) / (Ideal.absNorm v.asIdeal : ℝ) ^ (d + 1) := by
  letI := placeResidueFintype v
  haveI := place_integer_compact v
  obtain ⟨π,hπ,hk⟩ := place_uniformizer v
  have hr := residue_surjective (R := v.adicCompletionIntegers K)
  have he (x : v.adicCompletionIntegers K) : residue _ x = 0 ↔ π ∣ x := by
    rw [← RingHom.mem_ker,hk,Ideal.mem_span_singleton]
  have hq : Fintype.card (ResidueField (v.adicCompletionIntegers K)) =
      Ideal.absNorm v.asIdeal := by
    rw [← Nat.card_eq_fintype_card,place_residue_card]
  refine ⟨localIntegerHaar _,π,local_integer_haar,local_integer_probability,hπ,hk,?_,
    local_square_locallyConstant hr hπ he,?_,?_⟩
  · rw [local_square_card hπ hr hk,place_residue_card]
  · rw [local_haar_shell hr hπ he,hq]
  · intro d hd
    rw [local_haar_contact hr hπ he hd,hq]

end Manin
