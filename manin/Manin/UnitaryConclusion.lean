import Manin.UnitaryApplication
import Manin.UnitaryFubini

/-! A24. The cylinder comparison is now proved on the given test. -/

namespace Manin
open NumberField IsDedekindDomain Filter Topology
open scoped nonZeroDivisors Classical

variable {ι : Type} [Fintype ι] (F : Type) [Field F] [NumberField F]
    (E : ι → Type) [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)]

theorem unitary_simultaneous_of_continuation (χ : ∀ i, NarrowIdele (E i) →* ℂ)
    (hc : ∀ i, Continuous (χ i)) (hn : ∀ i x, ‖χ i x‖ = 1)
    (hd : ∀ i (a : (E i)ˣ), χ i (narrowDiagonal (E i) a) = 1)
    (ha : ∀ i t, χ i (unitaryArch (E i) t) = 1)
    (hz : ∀ i, UnitaryFullZeta (E i))
    (hl : ∀ i (v : HeightOneSpectrum (𝓞 (E i))),
      IsCompact (v.adicCompletionIntegers (E i) : Set (v.adicCompletion (E i))))
    (hJ : ∀ i, UnitarySchwartzContinuation (E i))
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
  exact unitary_simultaneous_of_transport F E χ hc hn hd ha hz hl hJ
    (fun i => unitary_cylinder_transport (hl i)) hk S

end Manin
