import Manin.LocalBranches

/-! §3, Lemma 3.3 (v1 lines 1470–1538). The base place is a finite place of
`F`. Its residue cardinality need not be a rational prime. The label records
the coordinate even when two extension fields coincide. The geometric local
mass estimate is separate from the identification of the predicted atoms.
For the manuscript application, `ι` is its full label set `I`, `K i` is
the chosen component `Fᵢ`, and `V` enumerates finite base places outside
`S`. Restrict the label family to `I′` for the twisted first-order term;
inactive labels contribute zero. The supplied character and contact test
must come from that same chosen family. -/

namespace Manin

open IsDedekindDomain
open scoped NumberField

variable {F : Type} [Field F] [NumberField F]
    {ι : Type} [Fintype ι] (K : ι → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, Algebra F (K i)] {S : Finset (HeightOneSpectrum (𝓞 F))}
    {V : ℕ → HeightOneSpectrum (𝓞 F)} (hV : Function.Injective V)
    (hcov : ∀ v, v ∉ S ↔ ∃ n, V n = v)

/-- Each labeled prime away from the omitted places occurs once, at its contraction. -/
noncomputable def unitaryActualPrimeIndex :
    (Σ i, PrimeAway (primeModulus (K i) S)) ≃
      (Σ i, Σ n, (fieldRow (K i) hcov).primes n) :=
  Equiv.sigmaCongrRight fun i ↦ primeModulusIndexEquiv (K i) hV hcov

/-- The whole fiber, including primes of higher residue degree, has a uniform bound. -/
theorem unitary_actual_prime_count (n : ℕ) :
    placeCount (fun i ↦ (fieldRow (K i) hcov).primes) n ≤ ∑ i, Module.finrank F (K i) := by
  apply placeCount_le
  intro i v
  rw [← Nat.cast_le (α := ENat), ← ENat.card_eq_coe_fintype_card]
  exact relativePrimes_encard_le_finrank (K i) (V v)

variable (χ : ∀ i, PrimeToIdeal (primeModulus (K i) S) → ℂ)

omit [Fintype ι] in
/-- The indexed prime gives the exact logarithmic shift and Euler coefficient,
with the residue degree retained in the norm. -/
theorem unitary_actual_prime_data (i : ι) (P : PrimeAway (primeModulus (K i) S)) :
    let x := (unitaryActualPrimeIndex K hV hcov ⟨i, P⟩).2
    let r := arithmeticRow (not_dvd_primeModulus_iff (K i) hcov) (χ i)
    P.val.under (𝓞 F) = (V x.1).asIdeal ∧
      0 < r.degree x.1 x.2 ∧
      placeNorm V x.1 ^ r.degree x.1 x.2 = idealNorm (primeToIdealOfPrime P) ∧
      rowLog (placeNorm V) r x.1 x.2 = Real.log (idealNorm (primeToIdealOfPrime P)) ∧
      rowWeight (placeNorm V) r x.1 x.2 =
        χ i (primeToIdealOfPrime P) / (idealNorm (primeToIdealOfPrime P) : ℂ) := by
  let hQ := not_dvd_primeModulus_iff (K i) hcov
  let e := primeIndexEquiv hV hQ
  let r := arithmeticRow hQ (χ i)
  have hn : placeNorm V (e P).1 ^ r.degree (e P).1 (e P).2 =
      idealNorm (primeToIdealOfPrime P) := by
    change (Ideal.absNorm (V (e P).1).asIdeal : ℝ) ^
      (V (e P).1).asIdeal.inertiaDeg (e P).2.val = (Ideal.absNorm P.val : ℝ)
    rw [← Nat.cast_pow, ← relativePrime_absNorm (e P).2.property, primeIndexEquiv_val hV hQ]
  refine ⟨primeIndexEquiv_under hV hQ P, relativePrime_inertiaDeg_pos (e P).2.property,
    hn, congrArg Real.log hn, ?_⟩
  change χ i (primeToIdealOfPrime (e.symm (e P))) /
    ((placeNorm V (e P).1 ^ r.degree (e P).1 (e P).2 : ℝ) : ℂ) = _
  rw [hn, e.symm_apply_apply]

/-- The first-order prediction uses exactly the primes of equal norm. An omitted
coordinate has zero phase at every prime, and a trivial character has phase one. -/
theorem unitary_actual_first_contact [DecidableEq ι]
    (t : ∀ i, IdealTwist (primeModulus (K i) S)) (n : ℕ) :
    firstContact (placeNorm V) (fun i ↦ twistRow hcov (t i)) n =
      atomMeasure 0 1 + ∑ i, ∑ P : (fieldRow (K i) hcov).primes n,
        if Ideal.absNorm (primeAwayOfOver (not_dvd_primeModulus_iff (K i) hcov)
            ⟨n, P⟩).val = Ideal.absNorm (V n).asIdeal then
          atomMeasure (Pi.single i (Real.log (placeNorm V n)))
            (branchPhase hcov (t i) n P / (placeNorm V n : ℂ)) else 0 := by
  rw [firstContact_branches hcov K t n]
  refine congrArg (atomMeasure 0 1 + ·) (Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun P _ ↦ ?_)
  let w : ↥((V n).asIdeal.primesOver (𝓞 (K i))) := P
  change (if (V n).asIdeal.inertiaDeg w.val = 1 then _ else _) =
    (if Ideal.absNorm w.val = Ideal.absNorm (V n).asIdeal then _ else _)
  simp only [relativePrime_equal_norm_iff w.property]

end Manin
