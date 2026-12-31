import Manin.RayComparison
import Manin.RayGRS
import Manin.NarrowOneLimits

/-! Apply the external results in their respective normalizations
to the conductor supplied by continuity and finite order. -/
namespace Manin
open NumberField IsDedekindDomain Filter Topology

variable {K : Type} [Field K] [NumberField K]

theorem ray_literature_limits {F : Type} [Field F] [NumberField F] [Algebra F K]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hg : 2 ≤ Module.finrank ℚ K → ∃ α : ℝ, Tendsto (fullZetaScaled K) (𝓝[>] (1 : ℝ)) (𝓝 α) ∧
      ∀ n : ℕ, GRSEstimate ((primeModulus K S) ^ n * primeModulus K S) α)
    (hm : ∀ n : ℕ, MilneModulus ((primeModulus K S) ^ n * primeModulus K S))
    (χ : NarrowIdele K →* ℂ) (hc : Continuous χ)
    (hf : ∃ n : ℕ, 0 < n ∧ ∀ x, χ x ^ n = 1)
    (hu : NarrowUnramified (primeModulus K S) χ)
    (hd : ∀ a : Kˣ, χ (narrowDiagonal K a) = 1) (hne : χ ≠ 1) :
    ∃ n : ℕ, let Q := (primeModulus K S) ^ n * primeModulus K S;
      (∀ P : Ideal (𝓞 K), Prime P → (P ∣ Q.val ↔ ∃ v ∈ S, P.under (𝓞 F) = v.asIdeal)) ∧
      Tendsto (fun X : ℝ => ((normWindow Q X).card : ℝ) / X) atTop
        (𝓝 (fullZetaResidue K * ∏ v ∈ S, (extensionZeta K v)⁻¹)) ∧
      Tendsto (fun X : ℝ => (∑ I ∈ normWindow Q X, narrowIdealWeight χ I) / (X : ℂ))
        atTop (𝓝 0) := by
  refine narrow_finite_limits_all S ?_ (fun n => ray_milne_comparison (hm n)) χ hc hf hu hd hne
  intro hn n
  obtain ⟨_,hz,he⟩ := hg hn
  exact grs_narrow_input hz (fun _ => he n)

end Manin
