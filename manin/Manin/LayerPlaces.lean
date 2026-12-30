import Manin.LayerGood
import Manin.LayerConductor

/-! §5, Lemma 5.1. Combine the polynomial, different and commutator
calculations over the finite places of a number field. -/

namespace Manin
open Filter IsDedekindDomain LieModule TensorProduct Polynomial
open scoped NumberField

variable {K L : Type*} [Field K] [NumberField K] [LieRing L] [LieAlgebra K L]
    {N : HeightOneSpectrum (𝓞 K) → Type*} [∀ v, Group (N v)]
    {lv : ∀ v, N v → v.adicCompletion K ⊗[K] L}
    {U : ∀ v, Set (N v)} {n : ℕ} {ξ : L} {ι : Type*} [Finite ι]

theorem cofinite_localLayer (hξ : ξ ∈ lowerCentralSeries K L L n)
    (θ : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K → ℂ)
    (D : ∀ v : HeightOneSpectrum (𝓞 K), Set (v.adicCompletion K))
    (htate : ∀ v : HeightOneSpectrum (𝓞 K), ∀ x : v.adicCompletion K,
      (∀ t ∈ v.adicCompletionIntegers K, θ v (t * x) = 1) →
      ∀ d ∈ D v, d * x ∈ v.adicCompletionIntegers K)
    (hdiff : ∀ v, ∀ d ∈ differentIdeal ℤ (𝓞 K),
      algebraMap (𝓞 K) (v.adicCompletion K) d ∈ D v)
    (hb : ∀ v : HeightOneSpectrum (𝓞 K), ∃ a : v.adicCompletion K, a + a = 1 ∧ LayerBCH (lv v) a n)
    (hi : ∀ v g, lv v g⁻¹ = -lv v g)
    (h : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K → N v)
    (hh : ∀ v t, lv v (h v t) = t • ((1 : v.adicCompletion K) ⊗ₜ[K] ξ))
    (P : ι → Polynomial K) (coord : ∀ v, N v → ι → v.adicCompletion K)
    (hpoly : ∀ᶠ v in cofinite, ∀ t i, coord v (h v t) i = aeval t (P i))
    (hU : ∀ᶠ v in cofinite, ∀ x, (∀ i, coord v x i ∈ v.adicCompletionIntegers K) → x ∈ U v) :
    ∀ᶠ v in cofinite, LocalLayer θ n lv
      (fun w => (w.adicCompletionIntegers K).toSubring.toAddSubgroup) U
      (fun w => {z | lv w z ∈ lowerCentralSeries (w.adicCompletion K)
        (w.adicCompletion K ⊗[K] L) (w.adicCompletion K ⊗[K] L) (n + 1)}) ξ v := by
  filter_upwards [cofinite_exp_line_mem P coord h U hpoly hU, cofinite_layer_conductor θ D htate hdiff]
    with v hu hc
  obtain ⟨a,ha,hb'⟩ := hb v
  exact localLayer_of_bch hξ ha hb' (hi v) hc (hh v) hu

end Manin
