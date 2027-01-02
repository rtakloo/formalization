import Manin.UnitaryWholeWedgeHouse
import Mathlib.RingTheory.DedekindDomain.AdicValuation

/-! Provisional A170. arXiv:2612.37749v1, §28, lines 6675–6686.
The residual action transports a local scalar multiple into the selected prime.
The global norm bound on a cleared coordinate of the inverse insertion excludes
positive scalar order. The local matrix identifications and separation are inputs. -/

namespace Manin

open IsDedekindDomain Module NumberField
open scoped Matrix

variable {F : Type*} [Field F] [NumberField F] (q : HeightOneSpectrum (𝓞 F))
  {J : Type*} [Fintype J]

/-- If the scalar has positive order, the residual matrix carries every
coordinate into the maximal ideal. A global integral lift after multiplying
by an integer still belongs to the prime of the selected place. -/
theorem unitary_whole_local_coordinate_mem
    (R : Matrix J J (q.adicCompletion F)) (hR : ∀ i j, Valued.v (R i j) ≤ 1)
    (w : J → q.adicCompletion F) (hw : ∀ i, Valued.v (w i) ≤ 1)
    {α : q.adicCompletion F} (hα : Valued.v α < 1)
    (i : J) (m : ℕ) (x : 𝓞 F)
    (hx : algebraMap F (q.adicCompletion F) (x : F) =
      (m : q.adicCompletion F) * (R *ᵥ (α • w)) i) :
    x ∈ q.asIdeal := by
  have hrow : Valued.v ((R *ᵥ (α • w)) i) ≤ Valued.v α := by
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul]
    apply mul_le_of_le_one_right zero_le'
    unfold Matrix.mulVec dotProduct
    apply Valued.v.map_sum_le
    intro j _
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le' (hR i j)).trans (hw j)
  have hm : Valued.v (m : q.adicCompletion F) ≤ 1 := by
    rw [← map_natCast (algebraMap (𝓞 F) (q.adicCompletion F)) m,
      q.valuedAdicCompletion_eq_valuation]
    exact q.valuation_le_one _
  have hx' : Valued.v (algebraMap F (q.adicCompletion F) (x : F)) < 1 := by
    rw [hx, map_mul]
    exact (mul_le_of_le_one_left zero_le' hm).trans_lt (hrow.trans_lt hα)
  have hv := (q.valuedAdicCompletion_eq_valuation (K := F) x).symm.trans_lt hx'
  exact Ideal.dvd_span_singleton.mp ((q.valuation_lt_one_iff_dvd (K := F) x).mp hv)

variable {M ι : Type*} [AddCommGroup M] [Module F M] [Fintype ι] [LinearOrder ι]
  {t : ℕ}

/-- In the ordered exterior coordinates let `z` represent the inverse full
frame acting on the generator wedge, and `w` its integral local generator.
The residual matrix `R` recovers the inverse insertion from `z`. If the contact
matrix `G` takes `z` into the local lattice, then it also takes `w` there.
In particular no coordinate of `G *ᵥ w` can attain a positive pole order. -/
theorem unitary_whole_wedge_local_integral
    (e : Basis ι F M) {b : Fin t → M} (hb : LinearIndependent F b) {H P : ℝ}
    (hgen : ∀ i j, ∃ x : 𝓞 F, (x : F) = e.repr (b i) j ∧ house (x : F) ≤ H)
    (T : M ≃ₗ[F] M) {d : ℕ} (hd : 0 < d)
    (hT : ∀ i j, ∃ y : 𝓞 F, (y : F) = (d : F) * e.repr (T (e i)) j ∧
      house (y : F) ≤ P)
    {p : ℕ} (hq : Ideal.absNorm q.asIdeal = p)
    (hsep : ((t.factorial : ℝ) * ((Fintype.card ι : ℝ) * P * H) ^ t) ^ finrank ℚ F <
      (p : ℝ))
    (R G : Matrix (Fin t ↪o ι) (Fin t ↪o ι) (q.adicCompletion F))
    (hR : ∀ i j, Valued.v (R i j) ≤ 1)
    (w z : (Fin t ↪o ι) → q.adicCompletion F) (hw : ∀ i, Valued.v (w i) ≤ 1)
    (α : q.adicCompletion F) (hz : z = α • w)
    (hG : ∀ i, Valued.v ((G *ᵥ z) i) ≤ 1)
    (hloc : ∀ i, algebraMap F (q.adicCompletion F)
      (unitaryWholeWedgeCoord e i
        (exteriorPower.map t T.toLinearMap (exteriorPower.ιMulti F t b))) = (R *ᵥ z) i) :
    ∀ i, Valued.v ((G *ᵥ w) i) ≤ 1 := by
  have ha : 1 ≤ Valued.v α := by
    by_contra! hα
    obtain ⟨_, _, _, i, x, hx, hD, hbound⟩ :=
      unitary_whole_wedge_cleared_house e hb hgen T hd hT
    have hmem : x ∈ q.asIdeal := by
      apply unitary_whole_local_coordinate_mem q R hR w hw hα i (d ^ t) x
      rw [hx, map_smul, smul_eq_mul, map_mul, map_pow, map_natCast, hloc, hz, Nat.cast_pow]
    have hdvd : (p : ℤ) ∣ Algebra.norm ℤ x := by
      rw [← hq]
      exact Ideal.absNorm_dvd_norm_of_mem hmem
    have hsize : |Algebra.norm ℤ x| < (p : ℤ) := by
      exact_mod_cast hbound.trans_lt hsep
    have hp : p ∣ (Algebra.norm ℤ x).natAbs :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd)
    rw [← Int.natCast_natAbs] at hsize
    exact (not_le_of_gt hsize) (Nat.cast_le.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr hD) hp))
  intro i
  have hi := hG i
  rw [hz, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul] at hi
  exact (le_mul_of_one_le_left zero_le' ha).trans hi

end Manin
