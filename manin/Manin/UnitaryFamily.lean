import Manin.UnitaryCommon
import Manin.UnitaryTrivial
import Manin.UnitaryGlobal

/-! A12. Choose one set of omitted base places after fixing the finite
family of characters. All limits are pointwise in the character. -/

namespace Manin

open IsDedekindDomain Filter Topology
open scoped NumberField nonZeroDivisors Classical

variable {K : Type} [Field K] [NumberField K]

def UnitaryWindowResult (q : (Ideal (𝓞 K))⁰) (χ : NarrowIdele K →* ℂ) : Prop :=
  let A : ℂ := if χ = 1 then (rayResidue q (fullZetaResidue K) : ℂ) else 0
  Tendsto (fun X : ℝ => (∑ I ∈ normWindow q X, narrowIdealWeight χ I) / (X : ℂ))
    atTop (𝓝 A) ∧
  Tendsto (fun X : ℝ => (∑ I ∈ normWindow q X, star (narrowIdealWeight χ I)) / (X : ℂ))
    atTop (𝓝 A)

theorem unitary_enlarged_windows {q Q : (Ideal (𝓞 K))⁰} (h : UnitaryNested q Q)
    (χ : NarrowIdele K →* ℂ) (hc : Continuous χ) (hn : ∀ x, ‖χ x‖ = 1)
    (hd : ∀ a : Kˣ, χ (narrowDiagonal K a) = 1) (ha : ∀ t, χ (unitaryArch K t) = 1)
    (hu : NarrowUnramified q χ) (hz : UnitaryFullZeta K) (hk : SimplePoleTauberian)
    (ht : χ ≠ 1 → UnitaryTate q χ) :
    (χ ≠ 1 → UnitaryTate Q χ) ∧ UnitaryWindowResult Q χ := by
  have he : χ ≠ 1 → UnitaryTate Q χ :=
    fun hne => (unitary_nested_tate_iff h hu hz hn).mp (ht hne)
  refine ⟨he, ?_⟩
  unfold UnitaryWindowResult
  by_cases hne : χ = 1
  · subst χ
    simpa only [if_true] using unitary_trivial_windows Q hz hk
  · simp only [if_neg hne]
    exact unitary_single_cancellation
      ⟨hc, hn, hd, ha, unitary_nested_unramified h hu, hne⟩ hz (he hne) hk

variable {ι : Type} [Fintype ι] (F : Type) [Field F] [NumberField F]
    (E : ι → Type) [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)]

/-- Each character starts with its own admissible modulus. At every
further enlargement, unramifiedness, the comparison and both limits hold. -/
theorem unitary_family_windows (χ : ∀ i, NarrowIdele (E i) →* ℂ)
    (hc : ∀ i, Continuous (χ i)) (hn : ∀ i x, ‖χ i x‖ = 1)
    (hd : ∀ i (a : (E i)ˣ), χ i (narrowDiagonal (E i) a) = 1)
    (ha : ∀ i t, χ i (unitaryArch (E i) t) = 1)
    (q : ∀ i, (Ideal (𝓞 (E i)))⁰) (hu : ∀ i, NarrowUnramified (q i) (χ i))
    (ht : ∀ i, χ i ≠ 1 → UnitaryTate (q i) (χ i))
    (hz : ∀ i, UnitaryFullZeta (E i)) (hk : SimplePoleTauberian)
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ T, S ⊆ T ∧ ∀ U, T ⊆ U → ∀ i,
      let Q := primeModulus (E i) U
      UnitaryNested (q i) Q ∧ NarrowUnramified Q (χ i) ∧
      rayResidue Q (fullZetaResidue (E i)) =
        fullZetaResidue (E i) * ∏ v ∈ U, (extensionZeta (E i) v)⁻¹ ∧
      (χ i ≠ 1 → UnitaryTate Q (χ i)) ∧ UnitaryWindowResult Q (χ i) := by
  obtain ⟨T, hT, hcov⟩ := unitary_common_cover F E q S
  refine ⟨T, hT, fun U hU i => ?_⟩
  have h := hcov U hU i
  exact ⟨h, unitary_nested_unramified h (hu i), rayResidue_primeModulus (E i) U _,
    unitary_enlarged_windows h (χ i) (hc i) (hn i) (hd i) (ha i) (hu i) (hz i) hk (ht i)⟩

/-- Choose all initial moduli from continuity. No ramification set
independent of the characters is used. -/
theorem unitary_family_global (χ : ∀ i, NarrowIdele (E i) →* ℂ)
    (hc : ∀ i, Continuous (χ i)) (hn : ∀ i x, ‖χ i x‖ = 1)
    (hd : ∀ i (a : (E i)ˣ), χ i (narrowDiagonal (E i) a) = 1)
    (ha : ∀ i t, χ i (unitaryArch (E i) t) = 1)
    (hz : ∀ i, UnitaryFullZeta (E i)) (hl : ∀ i, UnitaryLocalData (E i))
    (hm : UnitaryMellin) (hJ : ∀ i, UnitaryContinuation (E i))
    (hf : ∀ i, UnitaryFactorization (E i)) (hk : SimplePoleTauberian)
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ T, S ⊆ T ∧ ∀ U, T ⊆ U → ∀ i,
      NarrowUnramified (primeModulus (E i) U) (χ i) ∧
      UnitaryWindowResult (primeModulus (E i) U) (χ i) := by
  obtain ⟨T, hT, hram⟩ := unitary_common_support F E χ hc hn S
  let q := fun i => primeModulus (E i) T
  have hu : ∀ i, NarrowUnramified (q i) (χ i) := hram T (Finset.Subset.refl T)
  have ht (i : ι) (hne : χ i ≠ 1) : UnitaryTate (q i) (χ i) :=
    unitary_global_tate ⟨hc i, hn i, hd i, ha i, hu i, hne⟩ (hz i) (hl i) hm (hJ i) (hf i)
  obtain ⟨R, hR, h⟩ := unitary_family_windows F E χ hc hn hd ha q hu ht hz hk T
  exact ⟨R, hT.trans hR, fun U hU i => ⟨(h U hU i).2.1, (h U hU i).2.2.2.2⟩⟩

end Manin
