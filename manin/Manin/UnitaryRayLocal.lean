import Manin.UnitaryArtin
import Manin.DeletedPrimes
import Manin.PrimeFibers

/-! §19. Group the deleted prime ideals by their rational primes.
Prime powers in the modulus have no effect on this product. -/

namespace Manin
open NumberField IsDedekindDomain
open scoped Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

noncomputable def unitaryAbove (K : Type) [Field K] [NumberField K] (p : ℕ) :
    Finset (HeightOneSpectrum (𝓞 K)) :=
  (show {v : HeightOneSpectrum (𝓞 K) | rationalPrimeBelow v = p}.Finite from
    Set.finite_of_encard_le_coe
      (primeFiber_encard_le_finrank (V := id) Function.injective_id p)).toFinset

theorem unitary_mem_above {v : HeightOneSpectrum (𝓞 K)} {p : ℕ} :
    v ∈ unitaryAbove K p ↔ rationalPrimeBelow v = p :=
  Set.Finite.mem_toFinset _

theorem unitary_above_card (K : Type) [Field K] [NumberField K] (p : ℕ) :
    (unitaryAbove K p).card ≤ Module.finrank ℚ K := by
  have he : (↑(unitaryAbove K p) : Set (HeightOneSpectrum (𝓞 K))) =
      {v | rationalPrimeBelow v = p} := Set.ext fun _ => unitary_mem_above
  have hb : {v : HeightOneSpectrum (𝓞 K) | rationalPrimeBelow v = p}.encard ≤
      Module.finrank ℚ K := primeFiber_encard_le_finrank (V := id) Function.injective_id p
  rwa [← he, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at hb

noncomputable def unitaryLocalZeta (K : Type) [Field K] [NumberField K] (p : ℕ) : ℝ :=
  ∏ v ∈ unitaryAbove K p, (1 - (Ideal.absNorm v.asIdeal : ℝ)⁻¹)⁻¹

theorem unitary_local_zeta_inv (K : Type) [Field K] [NumberField K] (p : ℕ) :
    (unitaryLocalZeta K p)⁻¹ =
      ∏ v ∈ unitaryAbove K p, (1 - (Ideal.absNorm v.asIdeal : ℝ)⁻¹) := by
  rw [unitaryLocalZeta, Finset.prod_inv_distrib, inv_inv]

theorem unitary_local_zeta_pos (K : Type) [Field K] [NumberField K] (p : ℕ) :
    0 < unitaryLocalZeta K p := by
  refine Finset.prod_pos fun v _ => inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ ?_))
  exact lt_of_lt_of_le (by exact_mod_cast (rationalPrimeBelow_prime v).one_lt)
    (rationalPrimeBelow_le_absNorm v)

theorem unitary_ray_residue {q : (Ideal (𝓞 K))⁰} {S : Finset ℕ}
    (hs : UnitaryRaySupport q S) (α : ℝ) :
    rayResidue q α = α * ∏ p ∈ S, (unitaryLocalZeta K p)⁻¹ := by
  let T := S.biUnion (unitaryAbove K)
  have hd : Set.PairwiseDisjoint (↑S) (unitaryAbove K) := by
    intro p _ r _ hne
    refine Finset.disjoint_left.mpr fun v hp hr => ?_
    exact hne ((unitary_mem_above.mp hp).symm.trans (unitary_mem_above.mp hr))
  have hi : Function.Injective (fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal) :=
    fun _ _ h => HeightOneSpectrum.ext h
  have hm (P : Ideal (𝓞 K)) :
      P ∈ T.image (fun v => v.asIdeal) ↔ Prime P ∧ P ∣ q.val := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨p, hp, h⟩ := Finset.mem_biUnion.mp hv
      exact ⟨v.prime, (hs v).mpr ((unitary_mem_above.mp h).symm ▸ hp)⟩
    · rintro ⟨hP, h⟩
      let v : HeightOneSpectrum (𝓞 K) := ⟨P, Ideal.isPrime_of_prime hP, hP.ne_zero⟩
      exact ⟨v, Finset.mem_biUnion.mpr
        ⟨rationalPrimeBelow v, (hs v).mp h, unitary_mem_above.mpr rfl⟩, rfl⟩
  rw [rayResidue_eq_product α hm, Finset.prod_image hi.injOn]
  unfold T
  rw [Finset.prod_biUnion hd]
  simp_rw [unitary_local_zeta_inv]

end Manin
