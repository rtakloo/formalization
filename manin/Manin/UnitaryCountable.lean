import Manin.UnitaryInfinity
import Manin.PrimeListing

/-! A22. Second countability for the local fields and the idèle group. -/

namespace Manin

open NumberField InfinitePlace InfinitePlace.Completion IsDedekindDomain Filter Topology
open TopologicalSpace
open scoped Uniformity Classical

variable {K : Type} [Field K] [NumberField K]

private theorem units_countable (M : Type) [Monoid M] [TopologicalSpace M]
    [SecondCountableTopology M] : SecondCountableTopology Mˣ := by
  haveI : SecondCountableTopology Mᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

theorem unitaryAdic_countable (v : HeightOneSpectrum (𝓞 K)) :
    SecondCountableTopology (v.adicCompletion K) := by
  haveI : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  haveI : Countable (WithVal (v.valuation K)) := (WithVal.equiv _).injective.countable
  haveI : SeparableSpace (v.adicCompletion K) :=
    ⟨Set.range ((↑) : WithVal (v.valuation K) → v.adicCompletion K),
      Set.countable_range _, UniformSpace.Completion.denseRange_coe⟩
  haveI : Countable (WithZero (Multiplicative ℤ))ˣ :=
    by
      haveI : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)
      exact WithZero.unitsWithZeroEquiv.injective.countable
  haveI : (𝓤 (v.adicCompletion K)).IsCountablyGenerated :=
    (Valued.hasBasis_uniformity (v.adicCompletion K) (WithZero (Multiplicative ℤ))).isCountablyGenerated
  exact UniformSpace.secondCountable_of_separable _

theorem unitaryFinite_countable (v : HeightOneSpectrum (𝓞 K)) :
    SecondCountableTopology (v.adicCompletion K)ˣ := by
  haveI := unitaryAdic_countable v
  exact units_countable _

private theorem restricted_countable {ι : Type} [Countable ι] (R : ι → Type)
    (A : (i : ι) → Set (R i)) [∀ i, TopologicalSpace (R i)]
    [∀ i, SecondCountableTopology (R i)] (ho : ∀ i, IsOpen (A i)) :
    SecondCountableTopology (RestrictedProduct R A cofinite) := by
  let h (S : Finset ι) : cofinite ≤ 𝓟 (↑S : Set ι)ᶜ :=
    le_principal_iff.mpr S.finite_toSet.compl_mem_cofinite
  let U (S : Finset ι) := Set.range (RestrictedProduct.inclusion R A (h S))
  have he (S : Finset ι) := RestrictedProduct.isOpenEmbedding_inclusion_principal ho (h S)
  haveI : ∀ S, SecondCountableTopology (U S) := by
    intro S
    haveI : SecondCountableTopology (RestrictedProduct R A (𝓟 (↑S : Set ι)ᶜ)) :=
      (RestrictedProduct.isEmbedding_coe_of_principal (R := R) (A := A)
        (S := (↑S : Set ι)ᶜ)).secondCountableTopology
    exact (he S).toIsEmbedding.toHomeomorph.symm.isEmbedding.secondCountableTopology
  refine secondCountableTopology_of_countable_cover (U := U) (fun S => (he S).isOpen_range) ?_
  apply Set.eq_univ_of_forall
  intro x
  have hf := eventually_cofinite.mp x.property
  refine Set.mem_iUnion.mpr ⟨hf.toFinset, ?_⟩
  unfold U
  rw [RestrictedProduct.range_inclusion]
  apply eventually_principal.mpr
  intro i hi
  exact Classical.byContradiction fun hn => hi (hf.mem_toFinset.mpr hn)

theorem unitaryIdele_countable (K : Type) [Field K] [NumberField K] :
    SecondCountableTopology (NarrowIdele K) := by
  haveI := countable_heightOneSpectrum K
  haveI : ∀ v : HeightOneSpectrum (𝓞 K), SecondCountableTopology (v.adicCompletion K) :=
    unitaryAdic_countable
  haveI : SecondCountableTopology (FiniteAdeleRing (𝓞 K) K) :=
    restricted_countable (fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
      (fun v => v.adicCompletionIntegers K) (fun _ => Valued.valuationSubring_isOpen _)
  haveI : ∀ v : InfinitePlace K, SecondCountableTopology v.Completion :=
    fun v => (isometry_extensionEmbedding v).isEmbedding.secondCountableTopology
  haveI : SecondCountableTopology (InfiniteAdeleRing K) :=
    inferInstanceAs (SecondCountableTopology ((v : InfinitePlace K) → v.Completion))
  haveI : SecondCountableTopology (AdeleRing (𝓞 K) K) :=
    inferInstanceAs (SecondCountableTopology (InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K))
  exact units_countable _

end Manin
