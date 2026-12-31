import Manin.UnitaryFamily
import Manin.UnitaryComplex
import Manin.UnitaryComponents

/-! A16. All larger omitted sets work after fixing the finite family. -/

namespace Manin
open IsDedekindDomain NumberField Filter Topology
open scoped nonZeroDivisors Classical

variable {ι : Type} [Fintype ι] (F : Type) [Field F] [NumberField F]
    (E : ι → Type) [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)]

/-- The local compactness input is supplied separately by the coordinator.
The archimedean parameters and Mellin evaluations are proved here. -/
theorem unitary_simultaneous (χ : ∀ i, NarrowIdele (E i) →* ℂ)
    (hc : ∀ i, Continuous (χ i)) (hn : ∀ i x, ‖χ i x‖ = 1)
    (hd : ∀ i (a : (E i)ˣ), χ i (narrowDiagonal (E i) a) = 1)
    (ha : ∀ i t, χ i (unitaryArch (E i) t) = 1)
    (hz : ∀ i, UnitaryFullZeta (E i))
    (hl : ∀ i (v : HeightOneSpectrum (𝓞 (E i))),
      IsCompact (v.adicCompletionIntegers (E i) : Set (v.adicCompletion (E i))))
    (hJ : ∀ i, UnitaryContinuation (E i)) (hf : ∀ i, UnitaryFactorization (E i))
    (hk : SimplePoleTauberian) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ T, S ⊆ T ∧ ∀ U, T ⊆ U → ∀ i,
      let Q := primeModulus (E i) U
      NarrowUnramified Q (χ i) ∧
      rayResidue Q (fullZetaResidue (E i)) =
        fullZetaResidue (E i) * ∏ v ∈ U, (extensionZeta (E i) v)⁻¹ ∧
      (χ i ≠ 1 → UnitaryTate Q (χ i)) ∧
      (χ i ≠ 1 →
        Tendsto (fun X : ℝ => (∑ I ∈ normWindow Q X, narrowIdealWeight (χ i) I) / (X : ℂ))
          atTop (𝓝 0) ∧
        Tendsto (fun X : ℝ => (∑ I ∈ normWindow Q X, star (narrowIdealWeight (χ i) I)) / (X : ℂ))
          atTop (𝓝 0)) ∧
      (χ i = 1 →
        let R := (rayResidue Q (fullZetaResidue (E i)) : ℂ)
        Tendsto (fun X : ℝ => (∑ I ∈ normWindow Q X, narrowIdealWeight (χ i) I) / (X : ℂ))
          atTop (𝓝 R) ∧
        Tendsto (fun X : ℝ => (∑ I ∈ normWindow Q X, star (narrowIdealWeight (χ i) I)) / (X : ℂ))
          atTop (𝓝 R)) := by
  obtain ⟨T, hT, hram⟩ := unitary_common_support F E χ hc hn S
  let q := fun i => primeModulus (E i) T
  have hu : ∀ i, NarrowUnramified (q i) (χ i) := hram T (Finset.Subset.refl T)
  have ht (i : ι) (hne : χ i ≠ 1) : UnitaryTate (q i) (χ i) :=
    unitary_global_tate ⟨hc i, hn i, hd i, ha i, hu i, hne⟩ (hz i)
      ⟨hl i, unitary_matches_exists⟩ unitary_mellin_all (hJ i) (hf i)
  obtain ⟨R, hR, h⟩ := unitary_family_windows F E χ hc hn hd ha q hu ht hz hk T
  refine ⟨R, hT.trans hR, fun U hU i => ?_⟩
  obtain ⟨_, hr, hres, hcomp, hw⟩ := h U hU i
  refine ⟨hr, hres, hcomp, fun hne => ?_, fun he => ?_⟩
  · simpa only [UnitaryWindowResult, if_neg hne] using hw
  · simpa only [UnitaryWindowResult, if_pos he] using hw

end Manin
