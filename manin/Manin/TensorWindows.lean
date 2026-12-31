import Manin.UnitaryConclusion
import Manin.ValuationCompact
import Manin.FullResidue

/-! Lemma 8.3. Use the supplied ordinary residues in both norm-window
limits, on every further enlargement of the character-dependent set. -/

namespace Manin
open NumberField IsDedekindDomain Filter Topology
open scoped nonZeroDivisors Classical

variable {ι : Type} [Fintype ι] (F : Type) [Field F] [NumberField F]
    (E : ι → Type) [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)]

theorem tensor_windows {ρ : ι → ℝ} (χ : ∀ i, NarrowIdele (E i) →* ℂ)
    (hc : ∀ i, Continuous (χ i)) (hn : ∀ i x, ‖χ i x‖ = 1)
    (hd : ∀ i (a : (E i)ˣ), χ i (narrowDiagonal (E i) a) = 1)
    (ha : ∀ i t, χ i (unitaryArch (E i) t) = 1)
    (hz : ∀ i, OrdinaryZetaPole (E i) (ρ i))
    (hJ : ∀ i, UnitarySchwartzContinuation (E i))
    (hk : SimplePoleTauberian) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ T, S ⊆ T ∧ ∀ U, T ⊆ U → ∀ i,
      let Q := primeModulus (E i) U
      NarrowUnramified Q (χ i) ∧
      rayResidue Q (ρ i) =
        ρ i * ∏ v ∈ U, (extensionZeta (E i) v)⁻¹ ∧
      (χ i ≠ 1 → UnitaryTate Q (χ i)) ∧
      (χ i ≠ 1 →
        Tendsto (fun X : ℝ => (∑ I ∈ normWindow Q X, narrowIdealWeight (χ i) I) / (X : ℂ))
          atTop (𝓝 0) ∧
        Tendsto (fun X : ℝ => (∑ I ∈ normWindow Q X, star (narrowIdealWeight (χ i) I)) / (X : ℂ))
          atTop (𝓝 0)) ∧
      (χ i = 1 →
        let R := (rayResidue Q (ρ i) : ℂ)
        Tendsto (fun X : ℝ => (∑ I ∈ normWindow Q X, narrowIdealWeight (χ i) I) / (X : ℂ))
          atTop (𝓝 R) ∧
        Tendsto (fun X : ℝ => (∑ I ∈ normWindow Q X, star (narrowIdealWeight (χ i) I)) / (X : ℂ))
          atTop (𝓝 R)) := by
  obtain ⟨T,hT,h⟩ := unitary_simultaneous_of_continuation F E χ hc hn hd ha
    (fun i => unitaryFullZeta_of_ordinary (hz i))
    (fun _ => valuation_integer_compact) hJ hk S
  refine ⟨T,hT,fun U hU i => ?_⟩
  have hi := h U hU i
  rw [ordinary_zeta_residue (hz i)] at hi
  exact hi

end Manin
