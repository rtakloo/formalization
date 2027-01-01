import Manin.UnitaryCommon
import Manin.UnitaryTopology
import Manin.FrobeniusAverage

/-! §3, Lemma 3.2 (v1 lines 1332–1339, 1383–1412 and 1417–1438).
For each label in the geometrically trivial part, the input group is a
finite abelian Galois quotient through which the arithmetic residue
character factors. For the manuscript application, the labels are
`𝒥_b ⊆ 𝒥`, the extension field is its chosen `Fᵢ`, and the supplied
residue must factor on that component. The first-contact lifts, Frobenius,
phase law and reciprocity map to the quotient require separate geometric
identification. The triviality of the quotient character agrees with a
zero boundary class only after that identification. The other branches
use cancellation on the geometric image. -/

namespace Manin

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {S : Finset (HeightOneSpectrum (𝓞 F))} {G : Type} [CommGroup G]
    {Y : HeightOneSpectrum (𝓞 F) → Type}

/-- On the smooth first-contact lifts of a degree-one branch, the local phase
is the residue evaluated on Frobenius in the given finite quotient. -/
def UnitaryActualResidueExtraction (S : Finset (HeightOneSpectrum (𝓞 F)))
    (phase : ∀ v, Y v → ℂ) (lifts : ∀ w : HeightOneSpectrum (𝓞 K), Set (Y (unitaryBelow F w)))
    (ρ : G →* ℂ) (frob : HeightOneSpectrum (𝓞 K) → G) : Prop :=
  ∀ w, unitaryBelow F w ∉ S → Ideal.absNorm w.asIdeal = Ideal.absNorm (unitaryBelow F w).asIdeal →
    ∀ y ∈ lifts w, phase (unitaryBelow F w) y = ρ (frob w)

/-- The finite quotient of global reciprocity, with the sign fixed by the
residue convention. At good primes the local units map to one and additive
order +1, represented by multiplicative valuation exp(−1), maps to Frobenius. -/
def UnitaryActualResidueReciprocity [TopologicalSpace G]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (r : UnitaryClassGroup K →* G)
    (frob : HeightOneSpectrum (𝓞 K) → G) : Prop :=
  Continuous r ∧ Function.Surjective r ∧
  ∀ w : HeightOneSpectrum (𝓞 K), unitaryBelow F w ∉ S →
    ∀ x : NarrowIdele K, x.val.1 = 1 → (∀ u, u ≠ w → x.val.2 u = 1) →
      (Valued.v (x.val.2 w) = 1 → r (QuotientGroup.mk x) = 1) ∧
      (Valued.v (x.val.2 w) = Multiplicative.ofAdd (-1 : ℤ) →
        r (QuotientGroup.mk x) = frob w)

/-- The arithmetic character at a single label, including the trivial
residue. The modulus power retains all exclusions when its exponent is zero. -/
def UnitaryActualResidueRay (S : Finset (HeightOneSpectrum (𝓞 F)))
    (phase : ∀ v, Y v → ℂ) (lifts : ∀ w : HeightOneSpectrum (𝓞 K), Set (Y (unitaryBelow F w)))
    (ρ : G →* ℂ) (χ : NarrowIdele K →* ℂ) : Prop :=
  let q := primeModulus K S
  Continuous χ ∧ (∃ m : ℕ, 0 < m ∧ ∀ x, χ x ^ m = 1) ∧
  (∀ a : Kˣ, χ (narrowDiagonal K a) = 1) ∧ NarrowUnramified q χ ∧ (χ = 1 ↔ ρ = 1) ∧
  ∃ n : ℕ, let Q := q ^ n * q;
    ∃ ψ : NarrowClass Q →* ℂ, (ψ = 1 ↔ ρ = 1) ∧
      (∀ c, ψ c ^ Nat.card (NarrowClass Q) = 1) ∧
      (∀ I : PrimeToIdeal Q, narrowIdealWeight χ I = ψ (narrowClass I)) ∧
      ∀ P : PrimeAway Q, let w := narrowPlace P;
        (∀ x, NarrowUniformizer P x → χ x = ψ (narrowClass (primeToIdealOfPrime P))) ∧
        (Ideal.absNorm w.asIdeal = Ideal.absNorm (unitaryBelow F w).asIdeal →
          ∀ y ∈ lifts w, phase (unitaryBelow F w) y =
            ψ (narrowClass (primeToIdealOfPrime P)))

variable [Finite G] [TopologicalSpace G] [DiscreteTopology G]
    {phase : ∀ v, Y v → ℂ} {lifts : ∀ w : HeightOneSpectrum (𝓞 K), Set (Y (unitaryBelow F w))}
    {ρ : G →* ℂ} {r : UnitaryClassGroup K →* G} {frob : HeightOneSpectrum (𝓞 K) → G}

/-- Pull back the residue character, then use the finite conductor and
narrow class comparison for all good primes and all allowed ideals. -/
theorem unitary_actual_residue (hg : UnitaryActualResidueExtraction S phase lifts ρ frob)
    (hr : UnitaryActualResidueReciprocity S r frob)
    (hm : ∀ n : ℕ, NarrowMilne ((primeModulus K S) ^ n * primeModulus K S)) :
    ∃ χ, UnitaryActualResidueRay S phase lifts ρ χ := by
  let q := primeModulus K S
  let π := QuotientGroup.mk' (narrowDiagonal K).range
  let χ := ρ.comp (r.comp π)
  have hc : Continuous χ :=
    (continuous_of_discreteTopology (f := ρ)).comp (hr.1.comp QuotientGroup.continuous_mk)
  have hf : ∃ m : ℕ, 0 < m ∧ ∀ x, χ x ^ m = 1 :=
    ⟨Nat.card G, Nat.card_pos, fun x ↦ by
      change ρ (r (π x)) ^ Nat.card G = 1
      rw [← map_pow, pow_card_eq_one', map_one]⟩
  have hd (a : Kˣ) : χ (narrowDiagonal K a) = 1 := by
    have h : π (narrowDiagonal K a) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩
    change ρ (r (π (narrowDiagonal K a))) = 1
    rw [h, map_one, map_one]
  have hu : NarrowUnramified q χ := by
    intro w hw x hx hv he
    have hs : unitaryBelow F w ∉ S := fun h ↦ hw ((unitaryBelow_dvd F w S).mpr h)
    change ρ (r (QuotientGroup.mk x)) = 1
    rw [(hr.2.2 w hs x hx he).1 hv, map_one]
  have ht : χ = 1 ↔ ρ = 1 := by
    constructor
    · intro h
      ext g
      obtain ⟨z, rfl⟩ := hr.2.1 g
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
      change χ x = 1
      rw [h]
      rfl
    · intro h
      ext x
      change ρ (r (π x)) = 1
      rw [h]
      rfl
  have hdesc : ∃ n : ℕ, let Q := q ^ n * q;
      ∃ ψ : NarrowClass Q →* ℂ, (ψ = 1 ↔ ρ = 1) ∧
        ∀ I : PrimeToIdeal Q, narrowIdealWeight χ I = ψ (narrowClass I) := by
    by_cases h : χ = 1
    · refine ⟨0, 1, iff_of_true rfl (ht.mp h), fun I ↦ ?_⟩
      rw [unitary_weight, h]
      rfl
    · obtain ⟨n, ψ, hψ, _, he⟩ := narrow_finite_descent hm χ hc hf hu hd h
      exact ⟨n, ψ, iff_of_false hψ (mt ht.mpr h), he⟩
  obtain ⟨n, ψ, hψ, he⟩ := hdesc
  refine ⟨χ, hc, hf, hd, hu, ht, n, ψ, hψ, fun c ↦ ?_, he, fun P ↦ ?_⟩
  · rw [← map_pow, pow_card_eq_one', map_one]
  · let w := narrowPlace P
    have hs : unitaryBelow F w ∉ S := fun h ↦
      P.property.2 (((unitaryBelow_dvd F w S).mpr h).trans (dvd_mul_left _ _))
    have huQ : NarrowUnramified (q ^ n * q) χ :=
      unitary_nested_unramified (fun _ _ h ↦ h.trans (dvd_mul_left _ _)) hu
    have hp (x : NarrowIdele K) (hx : NarrowUniformizer P x) :
        χ x = ψ (narrowClass (primeToIdealOfPrime P)) :=
      (unitary_weight_prime huQ hx).symm.trans (he _)
    refine ⟨hp, fun hn y hy ↦ ?_⟩
    obtain ⟨x, hx⟩ := narrow_uniformizer_exists P
    refine (hg w hs hn y hy).trans (Eq.trans ?_ (hp x hx))
    change ρ (frob w) = ρ (r (QuotientGroup.mk x))
    rw [(hr.2.2 w hs x hx.1 hx.2.2).2 hx.2.1]

/-- Apply the single-label comparison on the actual family indexed by
the geometrically trivial residues, keeping repeated fields distinct. -/
theorem unitary_actual_residue_family {ι : Type} {E : ι → Type} [∀ i, Field (E i)]
    [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] {H : ι → Type} [∀ i, CommGroup (H i)]
    [∀ i, Finite (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, DiscreteTopology (H i)]
    (phase : ∀ v, Y v → ℂ)
    (lifts : ∀ i (w : HeightOneSpectrum (𝓞 (E i))), Set (Y (unitaryBelow F w)))
    (ρ : ∀ i, H i →* ℂ) (r : ∀ i, UnitaryClassGroup (E i) →* H i)
    (frob : ∀ i, HeightOneSpectrum (𝓞 (E i)) → H i)
    (hg : ∀ i, UnitaryActualResidueExtraction S phase (lifts i) (ρ i) (frob i))
    (hr : ∀ i, UnitaryActualResidueReciprocity S (r i) (frob i))
    (hm : ∀ i (n : ℕ), NarrowMilne ((primeModulus (E i) S) ^ n * primeModulus (E i) S)) :
    ∃ χ : ∀ i, NarrowIdele (E i) →* ℂ,
      ∀ i, UnitaryActualResidueRay S phase (lifts i) (ρ i) (χ i) := by
  choose χ hχ using fun i ↦ unitary_actual_residue (hg i) (hr i) (hm i)
  exact ⟨χ, hχ⟩

/-- The other branches have a nontrivial phase on the geometric image.
The sum over its Frobenius coset vanishes for every translate. -/
theorem unitary_actual_residue_coset {C : Type} [CommGroup C] [Fintype C]
    (χ : C →* ℂ) (hχ : χ ≠ 1) (θ : ℂ) : ∑ c, θ * χ c = 0 := by
  rw [← Finset.mul_sum, sum_ray_character_eq_zero hχ, mul_zero]

end Manin
