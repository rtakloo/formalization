import Manin.LocalModelMass
import Manin.PlaceHaar
import Manin.PlaceNorm

/-! Lemma 6.2. The normal scale and both reductions come from the
completion at the chosen finite place. Geometric and metric comparisons
on the compactification remain explicit. -/
namespace Manin
open IsDedekindDomain IsLocalRing MeasureTheory Set
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletionIntegers K)] [BorelSpace (v.adicCompletionIntegers K)]

/-- Choose the normal parameter and Haar probability before the dimension,
compactification, tube and the full residue charts are given. -/
theorem place_tube_measure :
    ∃ (σ : Measure (v.adicCompletionIntegers K)) (π : v.adicCompletionIntegers K),
      σ.IsAddHaarMeasure ∧ IsProbabilityMeasure σ ∧ π ≠ 0 ∧
      RingHom.ker (residue (v.adicCompletionIntegers K)) = Ideal.span {π} ∧
      (∀ x : v.adicCompletionIntegers K, π ∣ x → ¬ π ^ 2 ∣ x →
        ‖(x : v.adicCompletion K)‖ = (Ideal.absNorm v.asIdeal : ℝ)⁻¹) ∧
      ∀ {X Z I B : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
        {μ : Measure X} [IsFiniteMeasure μ] {z : X → Z} {a : Z → I} {w : Z → B}
        {e : I → B} {T : Finset I} {d : ℕ},
        1 ≤ d → IsLocallyConstant z → μ univ ≠ 0 →
        (∀ i ∈ T, LocalModelDisk σ (residue (v.adicCompletionIntegers K)) π d μ z a w e i) →
        IsClopen (contactTube z a w e T) ∧ IsProbabilityMeasure ((μ univ)⁻¹ • μ) ∧
          ((μ univ)⁻¹ • μ).real (contactTube z a w e T) =
            (T.card : ℝ) * ((Ideal.absNorm v.asIdeal : ℝ) - 1) /
              ((Ideal.absNorm v.asIdeal : ℝ) ^ (d + 1) * μ.real univ) := by
  haveI := place_integer_compact v
  letI := placeResidueFintype v
  obtain ⟨π,hπ,hk,hval⟩ := place_uniformizer_valuation v
  refine ⟨localIntegerHaar _,π,local_integer_haar,local_integer_probability,hπ,hk,
    fun _ => place_order_one_norm v hval hk,?_⟩
  intro X Z I B _ _ _ μ _ z a w e T d hd hz hne h
  have he (x : v.adicCompletionIntegers K) : residue _ x = 0 ↔ π ∣ x := by
    rw [← RingHom.mem_ker,hk,Ideal.mem_span_singleton]
  refine ⟨isClopen_contactTube hz,?_⟩
  have hc := local_model_mass residue_surjective hπ he hd hz hne h
  rwa [← Nat.card_eq_fintype_card,place_residue_card] at hc

end Manin
