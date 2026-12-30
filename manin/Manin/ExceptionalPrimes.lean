import Manin.PrimeModulus
import Manin.DeletedPrimes
import Manin.ResidueFactors

/-! §3, Lemma 3.3. The deleted prime factors of the residue group
by exceptional place, independently of ramification multiplicities. -/

namespace Manin

open IsDedekindDomain
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] (E : Type*) [Field E] [NumberField E]
    [Algebra K E]

/-- The local zeta value at one, including every prime over v. -/
noncomputable def extensionZeta (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  letI := (primesOver_finite v.asIdeal (𝓞 E)).fintype
  localZetaFactor (fun P : v.asIdeal.primesOver (𝓞 E) => (Ideal.absNorm P.val : ℝ))

theorem extensionZeta_eq_localZetaFactor (v : HeightOneSpectrum (𝓞 K))
    [Fintype (v.asIdeal.primesOver (𝓞 E))] :
    extensionZeta E v =
      localZetaFactor (fun P : v.asIdeal.primesOver (𝓞 E) => (Ideal.absNorm P.val : ℝ)) := by
  unfold extensionZeta
  exact congrArg (fun i => @localZetaFactor (v.asIdeal.primesOver (𝓞 E)) i
    (fun P => (Ideal.absNorm P.val : ℝ))) (Subsingleton.elim _ _)

theorem extensionZeta_pos (v : HeightOneSpectrum (𝓞 K)) : 0 < extensionZeta E v := by
  letI := (primesOver_finite v.asIdeal (𝓞 E)).fintype
  rw [extensionZeta_eq_localZetaFactor]
  apply localZetaFactor_pos
  intro P
  have hp : Ideal.absNorm P.val ≠ 0 :=
    mt Ideal.absNorm_eq_zero_iff.mp (relativePrime_ne_bot P.property)
  have h1 : Ideal.absNorm P.val ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp P.property.1.ne_top
  exact_mod_cast (show 1 < Ideal.absNorm P.val by omega)

/-- The reciprocal local factor is the correction contributed by this fiber. -/
theorem extensionZeta_inv (v : HeightOneSpectrum (𝓞 K)) :
    (extensionZeta E v)⁻¹ =
      ∏ P ∈ primesOverFinset v.asIdeal (𝓞 E), (1 - (Ideal.absNorm P : ℝ)⁻¹) := by
  letI := (primesOver_finite v.asIdeal (𝓞 E)).fintype
  rw [extensionZeta_eq_localZetaFactor, localZetaFactor, Finset.prod_inv_distrib, inv_inv]
  symm
  refine Finset.prod_subtype (p := fun P => P ∈ v.asIdeal.primesOver (𝓞 E)) _ ?_
    (fun P => 1 - (Ideal.absNorm P : ℝ)⁻¹)
  intro P
  rw [← coe_primesOverFinset v.ne_bot (𝓞 E)]
  exact Iff.rfl

theorem rayResidue_primeModulus (S : Finset (HeightOneSpectrum (𝓞 K))) (α : ℝ) :
    rayResidue (primeModulus E S) α = α * ∏ v ∈ S, (extensionZeta E v)⁻¹ := by
  classical
  let T := fun v : HeightOneSpectrum (𝓞 K) => primesOverFinset v.asIdeal (𝓞 E)
  have ht (v : HeightOneSpectrum (𝓞 K)) (P : Ideal (𝓞 E)) :
      P ∈ T v ↔ P ∈ v.asIdeal.primesOver (𝓞 E) := by
    rw [← coe_primesOverFinset v.ne_bot (𝓞 E)]
    exact Iff.rfl
  have hd : Set.PairwiseDisjoint (↑S) T := by
    intro v _ w _ hne
    apply Finset.disjoint_left.mpr
    intro P hv hw
    exact hne (HeightOneSpectrum.ext (((ht v P).mp hv).2.over.trans
      ((ht w P).mp hw).2.over.symm))
  have hm (P : Ideal (𝓞 E)) :
      P ∈ S.biUnion T ↔ Prime P ∧ P ∣ (primeModulus E S).val := by
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨v, hv, h⟩
      have ho := (ht v P).mp h
      have hP := Ideal.prime_of_isPrime (relativePrime_ne_bot ho) ho.1
      exact ⟨hP, (dvd_primeModulus_iff E S P hP).mpr ⟨v, hv, ho.2.over.symm⟩⟩
    · rintro ⟨hP, h⟩
      obtain ⟨v, hv, he⟩ := (dvd_primeModulus_iff E S P hP).mp h
      exact ⟨v, hv, (ht v P).mpr ⟨Ideal.isPrime_of_prime hP, ⟨he.symm⟩⟩⟩
  rw [rayResidue_eq_product α hm, Finset.prod_biUnion hd]
  simp_rw [extensionZeta_inv]
  rfl

theorem rayResidue_primeModulus_pos (S : Finset (HeightOneSpectrum (𝓞 K)))
    {α : ℝ} (hα : 0 < α) : 0 < rayResidue (primeModulus E S) α := by
  rw [rayResidue_primeModulus]
  exact mul_pos hα (Finset.prod_pos fun v _ => inv_pos.mpr (extensionZeta_pos E v))

theorem rayResidue_primeModulus_complex (S : Finset (HeightOneSpectrum (𝓞 K))) (α : ℝ) :
    (rayResidue (primeModulus E S) α : ℂ) =
      (α : ℂ) * ∏ v : S, (extensionZeta E v.val : ℂ)⁻¹ := by
  rw [rayResidue_primeModulus, Complex.ofReal_mul, Complex.ofReal_prod]
  simp_rw [Complex.ofReal_inv]
  rw [Finset.prod_coe_sort S (fun v => (extensionZeta E v : ℂ)⁻¹)]

end Manin
