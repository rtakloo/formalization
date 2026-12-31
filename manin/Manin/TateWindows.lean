import Manin.TateContinuation
import Manin.TensorWindows

/-! Lemma 8.3. Supply analytic continuation for every extension
from the elementary tensor theorem on the idèle class group. -/
namespace Manin
open NumberField IsDedekindDomain Filter Topology
open scoped nonZeroDivisors Classical

variable {ι : Type} [Fintype ι] (F : Type) [Field F] [NumberField F]
    (E : ι → Type) [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)]

theorem tate_windows {ρ : ι → ℝ} (χ : ∀ i, NarrowIdele (E i) →* ℂ)
    (hc : ∀ i, Continuous (χ i)) (hn : ∀ i x, ‖χ i x‖ = 1)
    (hd : ∀ i (a : (E i)ˣ), χ i (narrowDiagonal (E i) a) = 1)
    (ha : ∀ i t, χ i (unitaryArch (E i) t) = 1)
    (hz : ∀ i, OrdinaryZetaPole (E i) (ρ i))
    (hJ : ∀ i, UnitaryGeneralTate (E i))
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
  exact tensor_windows F E χ hc hn hd ha hz
    (fun i => tate_tensor_continuation (hJ i)) hk S

end Manin
