import Manin.IdealTwist

/-! §3, Lemma 3.2. All geometric branches still occur for an omitted
coordinate. Its predicted contribution on each of them is zero. -/

namespace Manin
open MeasureTheory IsDedekindDomain
open scoped NumberField

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
    {S : Finset (HeightOneSpectrum (𝓞 K))} {V : ℕ → HeightOneSpectrum (𝓞 K)}
    (hcov : ∀ w, w ∉ S ↔ ∃ n, V n = w)

theorem relativePrime_equal_norm_iff {v : HeightOneSpectrum (𝓞 K)} {P : Ideal (𝓞 E)}
    (hp : P ∈ v.asIdeal.primesOver (𝓞 E)) :
    Ideal.absNorm P = Ideal.absNorm v.asIdeal ↔ v.asIdeal.inertiaDeg P = 1 := by
  have hv : 1 < Ideal.absNorm v.asIdeal := by
    have h : 1 < (Ideal.absNorm v.asIdeal : ℝ) := one_lt_placeNorm (fun _ => v) 0
    exact_mod_cast h
  rw [relativePrime_absNorm hp]
  exact ⟨fun h => (pow_right_strictMono₀ hv).injective (h.trans (pow_one _).symm),
    fun h => by rw [h,pow_one]⟩

noncomputable def branchPhase (t : IdealTwist (primeModulus E S)) (v : ℕ)
    (P : (fieldRow E hcov).primes v) : ℂ :=
  match t with
  | .omitted => 0
  | .trivial => 1
  | .twisted χ => χ (primeToIdealOfPrime
      (primeAwayOfOver (not_dvd_primeModulus_iff E hcov) ⟨v,P⟩))

theorem norm_branchPhase_le {t : IdealTwist (primeModulus E S)} (ht : TwistBounds t)
    (v : ℕ) (P : (fieldRow E hcov).primes v) : ‖branchPhase hcov t v P‖ ≤ 1 := by
  cases t with
  | omitted => simp [branchPhase]
  | trivial => simp [branchPhase]
  | twisted χ => exact ht.2 _

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem branch_sum_eq (t : IdealTwist (primeModulus E S)) (v : ℕ) (x : I → ℝ) :
    (∑ P : (twistRow hcov t).primes v, if (twistRow hcov t).degree v P = 1 then
      atomMeasure x ((twistRow hcov t).phase v P / (placeNorm V v : ℂ)) else 0) =
    ∑ P : (fieldRow E hcov).primes v, if (fieldRow E hcov).degree v P = 1 then
      atomMeasure x (branchPhase hcov t v P / (placeNorm V v : ℂ)) else 0 := by
  cases t with
  | trivial => rfl
  | twisted χ => rfl
  | omitted =>
    letI : IsEmpty ((twistRow hcov (IdealTwist.omitted (q := primeModulus E S))).primes v) :=
      inferInstanceAs (IsEmpty Empty)
    rw [Finset.sum_eq_zero (fun P _ => isEmptyElim P)]
    symm
    refine Finset.sum_eq_zero fun P _ => ?_
    split
    · apply VectorMeasure.ext
      intro s hs
      rw [atomMeasure_apply _ _ hs]
      simp [branchPhase]
    · rfl

theorem firstContact_branches (F : I → Type) [∀ j, Field (F j)]
    [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    (t : ∀ j, IdealTwist (primeModulus (F j) S)) (v : ℕ) :
    firstContact (placeNorm V) (fun j => twistRow hcov (t j)) v =
    atomMeasure 0 1 + ∑ j, ∑ P : (fieldRow (F j) hcov).primes v,
      if (fieldRow (F j) hcov).degree v P = 1 then
        atomMeasure (Pi.single j (Real.log (placeNorm V v)))
          (branchPhase hcov (t j) v P / (placeNorm V v : ℂ)) else 0 := by
  unfold firstContact
  exact congrArg (atomMeasure 0 1 + ·) (Finset.sum_congr rfl fun j _ =>
    branch_sum_eq hcov (t j) v (Pi.single j (Real.log (placeNorm V v))))

end Manin
