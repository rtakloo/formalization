import Manin.UnitaryActualSupport
import Manin.UnitaryRayCount
import Manin.NarrowOneLimits

/-! §3, Lemma 3.3, Step 1 (v1 lines 1470–1518). The labels are the active
coordinates `I′`, including repetitions of the same field. The finite part
of the manuscript's exceptional set is `S` in the base field. The chosen
components and the identification of their characters with the geometric
phases are separate inputs. Only the finite-order case is considered here.
The GRS estimate and the Milne comparison are independent hypotheses. -/

namespace Manin

open NumberField IsDedekindDomain Filter Topology
open scoped Classical nonZeroDivisors

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {S : Finset (HeightOneSpectrum (𝓞 F))} {V : ℕ → HeightOneSpectrum (𝓞 F)}

/-- The coefficient of the ideal count after deleting all primes over the
finite part of the exceptional set. -/
noncomputable def unitaryActualResidueValue (E : Type) [Field E] [NumberField E] [Algebra F E]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  fullZetaResidue E * ∏ v ∈ S, (extensionZeta E v)⁻¹

/-- The same modulus is used for the ordinary count, twisted mean, translated
test and prime row. The character formula uses the deleted residue for the
trivial character and zero for a nontrivial character. -/
def UnitaryActualNarrowResult (S : Finset (HeightOneSpectrum (𝓞 F)))
    (V : ℕ → HeightOneSpectrum (𝓞 F)) (Q : (Ideal (𝓞 E))⁰) (χ : NarrowIdele E →* ℂ) : Prop :=
  let c := unitaryActualResidueValue E S
  let a : ℂ := if χ = 1 then (c : ℂ) else 0
  (∀ P : Ideal (𝓞 E), Prime P → (P ∣ Q.val ↔ ∃ v ∈ S, P.under (𝓞 F) = v.asIdeal)) ∧
  rayResidue Q (fullZetaResidue E) = c ∧
  Tendsto (fun X : ℝ ↦ ((normWindow Q X).card : ℝ) / X) atTop (𝓝 c) ∧
  Tendsto (fun X : ℝ ↦ (∑ I ∈ normWindow Q X, narrowIdealWeight χ I) / (X : ℂ))
    atTop (𝓝 a) ∧
  IntervalBound (fun I : PrimeToIdeal Q ↦ Real.log (idealNorm I))
    (fun I ↦ narrowIdealWeight χ I / (idealNorm I : ℂ)) ∧
  (∀ ψ : ℝ → ℂ, Continuous ψ → HasCompactSupport ψ →
    Tendsto (fun t : ℝ ↦ ∑' I : PrimeToIdeal Q,
      narrowIdealWeight χ I / (idealNorm I : ℂ) * ψ (Real.log (idealNorm I) - t))
      atTop (𝓝 (a * ∫ x, ψ x))) ∧
  ∃ hQ : ∀ P : Ideal (𝓞 E), Prime P → (¬ P ∣ Q.val ↔ ∃ n, P.under (𝓞 F) = (V n).asIdeal),
    ValidRow (placeNorm V) (arithmeticRow hQ (narrowIdealWeight χ)) a

private theorem actual_narrow_row (hV : Function.Injective V)
    (hcov : ∀ v, v ∉ S ↔ ∃ n, V n = v)
    {Q : (Ideal (𝓞 E))⁰} {χ : NarrowIdele E →* ℂ}
    (hf : ∃ m : ℕ, 0 < m ∧ ∀ x, χ x ^ m = 1)
    (hp : ∀ P : Ideal (𝓞 E), Prime P → (P ∣ Q.val ↔ ∃ v ∈ S, P.under (𝓞 F) = v.asIdeal))
    (hc : Tendsto (fun X : ℝ ↦ ((normWindow Q X).card : ℝ) / X) atTop
      (𝓝 (unitaryActualResidueValue E S)))
    (ht : Tendsto (fun X : ℝ ↦ (∑ I ∈ normWindow Q X, narrowIdealWeight χ I) / (X : ℂ))
      atTop (𝓝 (if χ = 1 then (unitaryActualResidueValue E S : ℂ) else 0))) :
    UnitaryActualNarrowResult S V Q χ := by
  have hs (P : Ideal (𝓞 E)) (hP : Prime P) :=
    (hp P hP).trans (dvd_primeModulus_iff E S P hP).symm
  have hQ (P : Ideal (𝓞 E)) (hP : Prime P) :=
    (not_congr (hs P hP)).trans (not_dvd_primeModulus_iff E hcov P hP)
  have hn (I : PrimeToIdeal Q) : ‖narrowIdealWeight χ I‖ ≤ 1 := by
    obtain ⟨m, hm, hχ⟩ := hf
    exact (unitary_weight_norm (fun x ↦ Complex.norm_eq_one_of_pow_eq_one (hχ x) hm.ne') I).le
  refine ⟨hp, (rayResidue_eq_of_same_prime_divisors hs _).trans (rayResidue_primeModulus E S _),
    hc, ht, intervalBound_ideal one_le_idealNorm (mem_normWindow Q) hc hn, ?_, hQ, ?_⟩
  · exact fun _ hψ hk ↦ (tendsto_ideal_series one_le_idealNorm (mem_normWindow Q)
      hc hn ht hψ hk).2
  · exact validRow_of_primeSupport hV hQ hn
      (eulerCoordinate_ideal (unitary_weight_multiplicative χ) hn hc ht)

/-- A single active label. For a nontrivial character, the conductor comes
from the same application of the narrow limits as the two means. For the
trivial character the original modulus suffices. -/
theorem unitary_actual_narrow_label (hV : Function.Injective V)
    (hcov : ∀ v, v ∉ S ↔ ∃ n, V n = v)
    (hg : 2 ≤ Module.finrank ℚ E → ∀ n : ℕ, NarrowGRS ((primeModulus E S) ^ n * primeModulus E S))
    (hm : ∀ n : ℕ, NarrowMilne ((primeModulus E S) ^ n * primeModulus E S))
    (χ : NarrowIdele E →* ℂ) (hc : Continuous χ)
    (hf : ∃ m : ℕ, 0 < m ∧ ∀ x, χ x ^ m = 1)
    (hu : NarrowUnramified (primeModulus E S) χ)
    (hd : ∀ a : Eˣ, χ (narrowDiagonal E a) = 1) :
    ∃ n : ℕ, UnitaryActualNarrowResult S V ((primeModulus E S) ^ n * primeModulus E S) χ := by
  by_cases hχ : χ = 1
  · subst χ
    refine ⟨0, ?_⟩
    rw [pow_zero, one_mul]
    have hcnt : Tendsto (fun X : ℝ ↦ ((normWindow (primeModulus E S) X).card : ℝ) / X)
        atTop (𝓝 (unitaryActualResidueValue E S)) := by
      rw [unitaryActualResidueValue, ← rayResidue_primeModulus]
      by_cases hE : 2 ≤ Module.finrank ℚ E
      · have he := hg hE 0
        rw [pow_zero, one_mul] at he
        exact narrow_field_count hE he
      · have hp : 0 < Module.finrank ℚ E := Module.finrank_pos
        have h₁ : Module.finrank ℚ E = 1 := by omega
        rw [narrowOne_residue h₁]
        exact tendsto_degreeOne_count h₁ _
    refine actual_narrow_row hV hcov hf (dvd_primeModulus_iff E S) hcnt ?_
    simpa only [if_true, unitary_weight, MonoidHom.one_apply, Function.comp_def,
      Finset.sum_const, nsmul_eq_mul, mul_one, Complex.ofReal_div, Complex.ofReal_natCast] using
      (Complex.continuous_ofReal.tendsto _).comp hcnt
  · obtain ⟨n, hp, hcnt, ht⟩ := narrow_finite_limits_all S hg hm χ hc hf hu hd hχ
    exact ⟨n, actual_narrow_row hV hcov hf hp hcnt (by rw [if_neg hχ]; exact ht)⟩

/-- One exceptional set for the entire family, with a possibly different
conductor power at each label. The error constant works simultaneously for
all labels, all classes and all real cutoffs at least one. -/
theorem unitary_actual_narrow {ι : Type} [Fintype ι] (K : ι → Type)
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] [∀ i, Algebra F (K i)]
    (hV : Function.Injective V) (hcov : ∀ v, v ∉ S ↔ ∃ n, V n = v)
    (hg : ∀ i, 2 ≤ Module.finrank ℚ (K i) → ∀ n : ℕ,
      NarrowGRS ((primeModulus (K i) S) ^ n * primeModulus (K i) S))
    (hm : ∀ i (n : ℕ), NarrowMilne ((primeModulus (K i) S) ^ n * primeModulus (K i) S))
    (χ : ∀ i, NarrowIdele (K i) →* ℂ) (hc : ∀ i, Continuous (χ i))
    (hf : ∀ i, ∃ m : ℕ, 0 < m ∧ ∀ x, χ i x ^ m = 1)
    (hu : ∀ i, NarrowUnramified (primeModulus (K i) S) (χ i))
    (hd : ∀ i (a : (K i)ˣ), χ i (narrowDiagonal (K i) a) = 1) :
    ∃ (n : ι → ℕ) (B : ℝ), 0 ≤ B ∧ ∀ i,
      let Q := (primeModulus (K i) S) ^ n i * primeModulus (K i) S
      UnitaryActualNarrowResult S V Q (χ i) ∧
      ∀ j : NarrowClass Q, ∀ X : ℝ, 1 ≤ X →
        |((unitaryRayPrefix j X).card : ℝ) -
          unitaryActualResidueValue (K i) S / Nat.card (NarrowClass Q) * X| ≤
          B * X ^ (1 - (Module.finrank ℚ (K i) : ℝ)⁻¹) := by
  choose n hn using fun i ↦ unitary_actual_narrow_label hV hcov (hg i) (hm i)
    (χ i) (hc i) (hf i) (hu i) (hd i)
  choose b _ hb using fun i ↦ unitary_ray_estimate (fun h ↦ hg i h (n i))
  obtain ⟨B, hB⟩ := (Set.finite_range b).bddAbove
  refine ⟨n, max B 0, le_max_right _ _, fun i ↦ ⟨hn i, fun j X hX ↦ ?_⟩⟩
  have hi : b i ≤ max B 0 := (hB (Set.mem_range_self i)).trans (le_max_left _ _)
  have he := hb i j X hX
  rw [unitaryRayDensity, (hn i).2.1] at he
  exact he.trans (mul_le_mul_of_nonneg_right hi (Real.rpow_nonneg (zero_le_one.trans hX) _))

end Manin
