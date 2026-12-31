import Manin.RelativeCount

/-! Proposition 9.2, Step 1. Clear a Laurent sum by one monomial
depending only on its exponent vectors. Distinct formal exponents
need not define distinct characters on the finite residue torus. -/

namespace Manin

variable {I K : Type*} {d : ℕ} [Field K]

noncomputable def relativeShift (s : Finset I) (n : I → Fin d → ℤ) (j : Fin d) : ℕ :=
  s.sup (fun i => (-n i j).toNat)

noncomputable def relativeExponent (s : Finset I) (n : I → Fin d → ℤ) (i : I) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => ((relativeShift s n j : ℤ) + n i j).toNat)

noncomputable def relativeDegree (s : Finset I) (n : I → Fin d → ℤ) : ℕ :=
  s.sup (fun i => (relativeExponent s n i).sum (fun _ k => k))

noncomputable def relativeLaurent (s : Finset I) (n : I → Fin d → ℤ) (a : I → K)
    (b : Fin d → Kˣ) : K :=
  ∑ i ∈ s, (∏ j, (b j : K) ^ n i j) * a i

noncomputable def relativeMultiplier (s : Finset I) (n : I → Fin d → ℤ) (b : Fin d → Kˣ) : K :=
  ∏ j, (b j : K) ^ relativeShift s n j

noncomputable def relativePolynomial (s : Finset I) (n : I → Fin d → ℤ) (a : I → K) :
    MvPolynomial (Fin d) K :=
  ∑ i ∈ s, MvPolynomial.monomial (relativeExponent s n i) (a i)

variable {s : Finset I} {n : I → Fin d → ℤ} {a : I → K}

theorem relative_exponent_cast (n : I → Fin d → ℤ) {i : I} (hi : i ∈ s) (j : Fin d) :
    (relativeExponent s n i j : ℤ) = (relativeShift s n j : ℤ) + n i j := by
  have h : (-n i j).toNat ≤ relativeShift s n j :=
    Finset.le_sup (f := fun k => (-n k j).toNat) hi
  exact Int.toNat_of_nonneg (show 0 ≤ (relativeShift s n j : ℤ) + n i j by omega)

theorem relative_exponent_injOn (hn : Set.InjOn n (↑s : Set I)) :
    Set.InjOn (relativeExponent s n) (↑s : Set I) := by
  intro i hi k hk he
  apply hn hi hk
  funext j
  have h : (relativeExponent s n i j : ℤ) = (relativeExponent s n k j : ℤ) := by rw [he]
  rw [relative_exponent_cast n hi, relative_exponent_cast n hk] at h
  exact add_left_cancel h

theorem relative_polynomial_ne_zero (hn : Set.InjOn n (↑s : Set I))
    (ha : ∃ i ∈ s, a i ≠ 0) : relativePolynomial s n a ≠ 0 := by
  classical
  obtain ⟨i, hi, hne⟩ := ha
  have hc : MvPolynomial.coeff (relativeExponent s n i) (relativePolynomial s n a) = a i := by
    rw [relativePolynomial, MvPolynomial.coeff_sum, Finset.sum_eq_single_of_mem i hi]
    · rw [MvPolynomial.coeff_monomial, if_pos rfl]
    · intro k hk hki
      rw [MvPolynomial.coeff_monomial, if_neg (fun he => hki (relative_exponent_injOn hn hk hi he))]
  intro hz
  apply hne
  rw [← hc, hz, MvPolynomial.coeff_zero]

theorem relative_polynomial_degree (s : Finset I) (n : I → Fin d → ℤ) (a : I → K) :
    (relativePolynomial s n a).totalDegree ≤ relativeDegree s n := by
  unfold relativePolynomial
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  exact Finset.le_sup (f := fun k => (relativeExponent s n k).sum (fun _ r => r)) hi

theorem relative_multiplier_ne_zero (s : Finset I) (n : I → Fin d → ℤ) (b : Fin d → Kˣ) :
    relativeMultiplier s n b ≠ 0 := by
  unfold relativeMultiplier
  exact Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (b j).ne_zero)

theorem relative_polynomial_eval (s : Finset I) (n : I → Fin d → ℤ) (a : I → K)
    (b : Fin d → Kˣ) :
    MvPolynomial.eval (fun j => (b j : K)) (relativePolynomial s n a) =
      relativeMultiplier s n b * relativeLaurent s n a b := by
  rw [relativePolynomial, map_sum, relativeLaurent, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hprod : (∏ j, (b j : K) ^ relativeExponent s n i j) =
      relativeMultiplier s n b * ∏ j, (b j : K) ^ n i j := by
    rw [relativeMultiplier, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_natCast, relative_exponent_cast n hi, zpow_add₀ (b j).ne_zero, zpow_natCast]
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype (relativeExponent s n i)
    (fun j k => (b j : K) ^ k) (fun _ => pow_zero _), hprod, mul_comm (a i), mul_assoc]

theorem relative_laurent_zero (s : Finset I) (n : I → Fin d → ℤ) (a : I → K)
    (b : Fin d → Kˣ) :
    relativeLaurent s n a b = 0 ↔
      MvPolynomial.eval (fun j => (b j : K)) (relativePolynomial s n a) = 0 := by
  rw [relative_polynomial_eval, mul_eq_zero, or_iff_right (relative_multiplier_ne_zero s n b)]

theorem relative_laurent_fraction [Fintype K] [DecidableEq K]
    (hn : Set.InjOn n (↑s : Set I)) (ha : ∃ i ∈ s, a i ≠ 0) :
    ((Finset.univ.filter (fun b => relativeLaurent s n a b = 0)).card : ℝ) /
      Fintype.card (Fin d → Kˣ) ≤ (relativeDegree s n : ℝ) / ((Fintype.card K : ℝ) - 1) := by
  have hm : (Fintype.card K : ℝ) - 1 = (Fintype.card Kˣ : ℝ) := by
    rw [Fintype.card_units, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  refine (relative_bad_fraction (Q := relativeLaurent s n a) (relative_polynomial_ne_zero hn ha)
    (fun b => (relative_laurent_zero s n a b).mp)).trans ?_
  rw [hm]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (relative_polynomial_degree s n a))
    (Nat.cast_nonneg _)

end Manin
