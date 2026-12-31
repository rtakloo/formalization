import Manin.UnitaryTransport
import Manin.UnitaryTensor
import Manin.UnitarySimultaneous

/-! A20. Apply continuation for Schwartz tests and finite-cylinder
transport to the simultaneous limits. -/

namespace Manin
open NumberField MeasureTheory IsDedekindDomain Filter Topology
open scoped nonZeroDivisors Classical
attribute [local instance] unitaryBorel

def UnitarySchwartzTest {K : Type} [Field K] [NumberField K] (d : UnitaryArchData K) : Prop :=
  (∀ v, ∃ f : SchwartzMap ℝ ℂ, ∀ x, f x = unitaryRealGaussian (d.parity v) x) ∧
  (∀ v, ∃ f : SchwartzMap ℂ ℂ, ∀ x, f x = unitaryComplexGaussian (d.angular v) x) ∧
  ∃ f : SchwartzMap (mixedEmbedding.mixedSpace K) ℂ, ∀ x : InfiniteAdeleRing K,
    unitaryGaussian d x = f (InfiniteAdeleRing.ringEquiv_mixedSpace K x)

/-- Specialization of Tate 4.4.1 to the actual test. The two
exceptional characters are excluded in the differentiability clause. -/
def UnitarySchwartzContinuation (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (q : (Ideal (𝓞 K))⁰) (χ : NarrowIdele K →* ℂ) (d : UnitaryArchData K),
    UnitaryReady q χ d → UnitarySchwartzTest d → ∃ (μ : Measure (NarrowIdele K)) (J : ℂ → ℂ), UnitaryHaar μ ∧
    (∀ s : ℂ, (fun x => χ x * (unitaryNorm x : ℂ) ^ s) ≠ (fun _ => 1) →
      (fun x => χ x * (unitaryNorm x : ℂ) ^ s) ≠ (fun x => (unitaryNorm x : ℂ)) →
      DifferentiableAt ℂ J s) ∧
    ∀ s : ℂ, 1 < s.re → Integrable (unitaryIntegrand q χ d s) μ ∧
      J s = ∫ x, unitaryIntegrand q χ d s x ∂μ

theorem unitary_schwartz_continuation {K : Type} [Field K] [NumberField K]
    (h : UnitarySchwartzContinuation K) : UnitaryContinuation K :=
  fun q χ d hd => h q χ d hd ⟨fun _ => unitary_real_schwartz _, fun _ =>
    unitary_complex_schwartz _, unitary_gaussian_tensor d⟩

variable {ι : Type} [Fintype ι] (F : Type) [Field F] [NumberField F]
    (E : ι → Type) [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)]

theorem unitary_simultaneous_of_transport (χ : ∀ i, NarrowIdele (E i) →* ℂ)
    (hc : ∀ i, Continuous (χ i)) (hn : ∀ i x, ‖χ i x‖ = 1)
    (hd : ∀ i (a : (E i)ˣ), χ i (narrowDiagonal (E i) a) = 1)
    (ha : ∀ i t, χ i (unitaryArch (E i) t) = 1)
    (hz : ∀ i, UnitaryFullZeta (E i))
    (hl : ∀ i (v : HeightOneSpectrum (𝓞 (E i))),
      IsCompact (v.adicCompletionIntegers (E i) : Set (v.adicCompletion (E i))))
    (hJ : ∀ i, UnitarySchwartzContinuation (E i)) (hf : ∀ i, UnitaryCylinderTransport (E i))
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
  exact unitary_simultaneous F E χ hc hn hd ha hz hl
    (fun i => unitary_schwartz_continuation (hJ i))
    (fun i => unitary_transport_factorization (hl i) (hz i) (hf i)) hk S

end Manin
