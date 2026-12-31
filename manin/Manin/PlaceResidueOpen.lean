import Manin.PlaceHaar

/-! §6.2. The local integer ring embeds openly in its field of fractions.
Every residue class is clopen even in the ambient local field. -/

namespace Manin

open IsDedekindDomain IsLocalRing
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem place_integer_embedding :
    Topology.IsOpenEmbedding (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) := by
  have ho : IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
    Valued.valuationSubring_isOpen _
  exact ho.isOpenEmbedding_subtypeVal

theorem place_residue_isClopen (c : ResidueField (v.adicCompletionIntegers K)) :
    IsClopen (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) ''
      {s | residue (v.adicCompletionIntegers K) s = c}) := by
  letI := placeResidueFintype v
  haveI := place_integer_compact v
  obtain ⟨π, _, hk⟩ := place_uniformizer v
  have he (x : v.adicCompletionIntegers K) : residue _ x = 0 ↔ π ∣ x := by
    rw [← RingHom.mem_ker, hk, Ideal.mem_span_singleton]
  have hf := local_fiber_isClopen residue_surjective he c
  have hj := place_integer_embedding v
  exact ⟨(hf.1.isCompact.image hj.continuous).isClosed, hj.isOpenMap _ hf.2⟩

end Manin
