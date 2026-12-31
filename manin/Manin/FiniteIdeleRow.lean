import Manin.RayLimits
import Manin.ArithmeticRows

/-! Lemma 3.3, Step 1. A nontrivial finite-order idèle character gives
a zero-mean arithmetic row. The enlarged modulus comes from the same
application of the conductor theorem as the two ideal limits. -/
namespace Manin
open IsDedekindDomain Filter Topology
open scoped NumberField nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}

theorem narrowIdealWeight_multiplicative (χ : NarrowIdele K →* ℂ) :
    IdealMultiplicative (narrowIdealWeight (q := q) χ) := by
  constructor
  · intro I hI
    have h : idealExponentEquiv q I = 0 := by
      apply (idealExponentEquiv q).symm.injective
      rw [Equiv.symm_apply_apply]
      apply Subtype.ext
      change I.val = (0 : PrimeAway q →₀ ℕ).prod (fun P n => P.val ^ n)
      rw [Finsupp.prod_zero_index, hI]
    rw [narrowIdealWeight, h, Finsupp.prod_zero_index]
  · intro I J L hL
    have h : idealExponentEquiv q L = idealExponentEquiv q I + idealExponentEquiv q J := by
      apply (idealExponentEquiv q).symm.injective
      rw [Equiv.symm_apply_apply]
      apply Subtype.ext
      change L.val = (idealExponentEquiv q I + idealExponentEquiv q J).prod
        (fun P n => P.val ^ n)
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _),
        prod_idealExponentEquiv, prod_idealExponentEquiv, hL]
    unfold narrowIdealWeight
    rw [h, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)]

theorem narrowIdealWeight_prime (χ : NarrowIdele K →* ℂ) (P : PrimeAway q) :
    narrowIdealWeight χ (primeToIdealOfPrime P) = χ (narrow_uniformizer_exists P).choose := by
  have h : idealExponentEquiv q (primeToIdealOfPrime P) = Finsupp.single P 1 := by
    apply (idealExponentEquiv q).symm.injective
    rw [Equiv.symm_apply_apply]
    apply Subtype.ext
    change P.val = (Finsupp.single P (1 : ℕ)).prod (fun Q n => Q.val ^ n)
    rw [Finsupp.prod_single_index (h := fun (Q : PrimeAway q) (n : ℕ) => Q.val ^ n)
      (pow_zero _), pow_one]
  rw [narrowIdealWeight, h, Finsupp.prod_single_index
    (h := fun (Q : PrimeAway q) (n : ℕ) => χ (narrow_uniformizer_exists Q).choose ^ n)
      (pow_zero _), pow_one]

theorem norm_narrowIdealWeight (χ : NarrowIdele K →* ℂ)
    (hf : ∃ n : ℕ, 0 < n ∧ ∀ x, χ x ^ n = 1) (I : PrimeToIdeal q) :
    ‖narrowIdealWeight χ I‖ = 1 := by
  obtain ⟨n,hn,h⟩ := hf
  have hu (x : NarrowIdele K) : ‖χ x‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (h x) hn.ne'
  unfold narrowIdealWeight Finsupp.prod
  rw [norm_prod]
  exact Finset.prod_eq_one fun P _ => by rw [norm_pow, hu, one_pow]

theorem eulerCoordinate_narrowIdealWeight (χ : NarrowIdele K →* ℂ)
    (hf : ∃ n : ℕ, 0 < n ∧ ∀ x, χ x ^ n = 1) {c : ℝ}
    (hcnt : Tendsto (fun X : ℝ => ((normWindow q X).card : ℝ) / X) atTop (𝓝 c))
    (hmean : Tendsto (fun X : ℝ => (∑ I ∈ normWindow q X, narrowIdealWeight χ I) / (X : ℂ))
      atTop (𝓝 0)) :
    EulerCoordinate (fun P : PrimeAway q => Real.log (idealNorm (primeToIdealOfPrime P)))
      (fun P => narrowIdealWeight χ (primeToIdealOfPrime P) /
        (idealNorm (primeToIdealOfPrime P) : ℂ)) 0 :=
  eulerCoordinate_ideal (narrowIdealWeight_multiplicative χ)
    (fun I => (norm_narrowIdealWeight χ hf I).le) hcnt hmean

variable {F : Type} [Field F] [NumberField F] [Algebra F K]
    {V : ℕ → HeightOneSpectrum (𝓞 F)}

theorem validRow_narrowIdealWeight (hV : Function.Injective V)
    (hQ : ∀ P : Ideal (𝓞 K), Prime P → (¬ P ∣ q.val ↔ ∃ i, P.under (𝓞 F) = (V i).asIdeal))
    (χ : NarrowIdele K →* ℂ) (hf : ∃ n : ℕ, 0 < n ∧ ∀ x, χ x ^ n = 1) {c : ℝ}
    (hcnt : Tendsto (fun X : ℝ => ((normWindow q X).card : ℝ) / X) atTop (𝓝 c))
    (hmean : Tendsto (fun X : ℝ => (∑ I ∈ normWindow q X, narrowIdealWeight χ I) / (X : ℂ))
      atTop (𝓝 0)) :
    ValidRow (placeNorm V) (arithmeticRow hQ (narrowIdealWeight χ)) 0 :=
  validRow_of_primeSupport hV hQ (fun I => (norm_narrowIdealWeight χ hf I).le)
    (eulerCoordinate_narrowIdealWeight χ hf hcnt hmean)

theorem narrow_finite_valid_row (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hV : Function.Injective V) (hcov : ∀ v, v ∉ S ↔ ∃ n, V n = v)
    (hg : 2 ≤ Module.finrank ℚ K → ∃ α : ℝ, Tendsto (fullZetaScaled K) (𝓝[>] (1 : ℝ)) (𝓝 α) ∧
      ∀ n : ℕ, GRSEstimate ((primeModulus K S) ^ n * primeModulus K S) α)
    (hm : ∀ n : ℕ, MilneModulus ((primeModulus K S) ^ n * primeModulus K S))
    (χ : NarrowIdele K →* ℂ) (hc : Continuous χ)
    (hf : ∃ n : ℕ, 0 < n ∧ ∀ x, χ x ^ n = 1)
    (hu : NarrowUnramified (primeModulus K S) χ)
    (hd : ∀ a : Kˣ, χ (narrowDiagonal K a) = 1) (hne : χ ≠ 1) :
    ∃ n : ℕ, let Q := (primeModulus K S) ^ n * primeModulus K S;
      ∃ hQ : ∀ P : Ideal (𝓞 K), Prime P →
          (¬ P ∣ Q.val ↔ ∃ i, P.under (𝓞 F) = (V i).asIdeal),
        ValidRow (placeNorm V) (arithmeticRow hQ (narrowIdealWeight χ)) 0 := by
  obtain ⟨n,hp,hcnt,hmean⟩ := ray_literature_limits S hg hm χ hc hf hu hd hne
  let Q := (primeModulus K S) ^ n * primeModulus K S
  have hQ (P : Ideal (𝓞 K)) (hP : Prime P) :
      ¬ P ∣ Q.val ↔ ∃ i, P.under (𝓞 F) = (V i).asIdeal :=
    (not_congr ((hp P hP).trans (dvd_primeModulus_iff K S P hP).symm)).trans
      (not_dvd_primeModulus_iff K hcov P hP)
  exact ⟨n,hQ,validRow_narrowIdealWeight hV hQ χ hf hcnt hmean⟩

end Manin
