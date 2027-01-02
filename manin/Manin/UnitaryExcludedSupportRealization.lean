import Manin.UnitaryMarkBlockCollision
import Manin.UnitaryMarkFinalNorm

/-! Provisional A132. arXiv:2612.37749v1, §§28, 32, 34, lines 6551–6559,
7431–7442 and 7852–7860. The excluded product retains the full residual
norm. The frame and the local support comparison are geometric inputs.
The fixed state support contributes just once, even when supports overlap. -/

namespace Manin

open NumberField Real Filter
open scoped Classical nonZeroDivisors

/-- A common envelope for the nonstandard primes and a rational denominator
of the chosen frame and its inverse, before any active prime is selected. -/
structure UnitaryExcludedFrame where
  nonstandard : Finset ℕ
  denominator : ℕ

/-- Separate polynomial bounds at `B = exp L`. -/
def UnitaryExcludedFrame.Bounds (f : UnitaryExcludedFrame) (L P Q : ℝ) : Prop :=
  (∀ p ∈ f.nonstandard, p.Prime) ∧ 0 < f.denominator ∧
    (∏ p ∈ f.nonstandard, (p : ℝ)) ≤ exp (P * L) ∧
    (f.denominator : ℝ) ≤ exp (Q * L)

variable {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Field (K i)]
    [∀ i, NumberField (K i)] (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (states : Finset ℕ)

/-- The product depends on the frozen background, including its frame
envelope. Prime multiplicities do not change the collision test. -/
noncomputable def unitaryExcludedInteger (f : UnitaryExcludedFrame) (J : UnitaryTuple q) : ℕ :=
  unitaryTupleNorm q J * (∏ p ∈ f.nonstandard, p) * f.denominator * (∏ p ∈ states, p)

/-- The exact prime support of the product is the union of its four supports.
The residual norm divides the product even when the supports overlap. -/
theorem unitary_excluded_support (hs : ∀ p ∈ states, p.Prime)
    (f : UnitaryExcludedFrame) (J : UnitaryTuple q) {L D P Q : ℝ} (hL : 1 ≤ L)
    (hn : (unitaryTupleNorm q J : ℝ) ≤ exp (D * L)) (hf : f.Bounds L P Q) :
    let m := unitaryExcludedInteger q states f J
    let R := D + P + Q + log (∏ p ∈ states, (p : ℝ))
    0 < m ∧ (m : ℝ) ≤ exp (R * L) ∧ unitaryTupleNorm q J ∣ m ∧
      m.primeFactors =
        (unitaryTupleNorm q J).primeFactors ∪ f.nonstandard ∪ f.denominator.primeFactors ∪
          states ∧
      (m.primeFactors.card : ℝ) ≤ R * L / log 2 := by
  obtain ⟨hp, hd, hP, hQ⟩ := hf
  have hn' := unitary_tuple_norm_pos q J
  have hp' : 0 < ∏ p ∈ f.nonstandard, p := Finset.prod_pos fun p h ↦ (hp p h).pos
  have hs' : 0 < ∏ p ∈ states, p := Finset.prod_pos fun p h ↦ (hs p h).pos
  have ht : 1 ≤ ∏ p ∈ states, (p : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast hs'
  have hb : (unitaryExcludedInteger q states f J : ℝ) ≤
      exp ((D + P + Q + log (∏ p ∈ states, (p : ℝ))) * L) := by
    rw [unitaryExcludedInteger, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_prod,
      Nat.cast_prod,
      add_mul, add_mul, add_mul, exp_add, exp_add, exp_add]
    refine mul_le_mul (mul_le_mul (mul_le_mul hn hP (by positivity) (exp_pos _).le)
      hQ (Nat.cast_nonneg _) (by positivity)) ?_ (by positivity) (by positivity)
    exact (exp_log (zero_lt_one.trans_le ht)).symm.trans_le
      (exp_le_exp.mpr (le_mul_of_one_le_right (log_nonneg ht) hL))
  refine ⟨mul_pos (mul_pos (mul_pos hn' hp') hd) hs', hb,
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _, ?_,
    unitary_excluded_card _ (fun _ ↦ Nat.prime_of_mem_primeFactors) ?_⟩
  · rw [unitaryExcludedInteger, Nat.primeFactors_mul (mul_pos (mul_pos hn' hp') hd).ne' hs'.ne',
      Nat.primeFactors_mul (mul_pos hn' hp').ne' hd.ne', Nat.primeFactors_mul hn'.ne' hp'.ne',
      Nat.primeFactors_prod hp, Nat.primeFactors_prod hs]
  · rw [← Nat.cast_prod]
    exact (Nat.cast_le.mpr (Nat.le_of_dvd (mul_pos (mul_pos (mul_pos hn' hp') hd) hs')
      (Nat.prod_primeFactors_dvd _))).trans hb

/-- For a retained realization, its local nonstandard primes and denominator
must be covered by the common frame. A single pointwise frame also suffices
when the realization is fixed. -/
theorem unitary_excluded_support_cover (hs : ∀ p ∈ states, p.Prime)
    (f : UnitaryExcludedFrame) (J : UnitaryTuple q)
    (hp : ∀ p ∈ f.nonstandard, p.Prime) (hd : 0 < f.denominator)
    (localPrimes : Finset ℕ) (den : ℕ) (hlocal : localPrimes ⊆ f.nonstandard)
    (hden : den ∣ f.denominator) :
    let m := unitaryExcludedInteger q states f J
    den ∣ m ∧ localPrimes ∪ den.primeFactors ∪ states ⊆ m.primeFactors := by
  have hp' : 0 < ∏ p ∈ f.nonstandard, p := Finset.prod_pos fun p h ↦ (hp p h).pos
  have hs' : 0 < ∏ p ∈ states, p := Finset.prod_pos fun p h ↦ (hs p h).pos
  have hn := unitary_tuple_norm_pos q J
  refine ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hden _) _, ?_⟩
  rw [unitaryExcludedInteger, Nat.primeFactors_mul (mul_pos (mul_pos hn hp') hd).ne' hs'.ne',
    Nat.primeFactors_mul (mul_pos hn hp').ne' hd.ne', Nat.primeFactors_mul hn.ne' hp'.ne',
    Nat.primeFactors_prod hp, Nat.primeFactors_prod hs]
  exact Finset.union_subset_union
    (Finset.union_subset_union (hlocal.trans Finset.subset_union_right)
      (Nat.primeFactors_mono hden hd.ne')) (Finset.Subset.refl _)

variable {α κ σ : Type} [Fintype α] [Fintype κ] {S : Finset ℕ} {δ ζ P Q : ℝ}
    (I : ι → Set ℝ) (ℓ : σ → (ι → ℝ) →L[ℝ] ℝ) (mesh : UnitaryMarkMesh κ δ)
    {a b : ι → ℝ}

/-- The same exponent serves the terminal frozen boxes and all intermediate
half-margin boxes. The intermediate envelope is fixed as a function of the
residual tuple alone. At the terminal stage the envelope may depend on the
cell index, but must be common to all realizations in that fibre. -/
theorem unitary_excluded_support_realization (hs : ∀ p ∈ states, p.Prime)
    (hi : ∀ i, UnitaryInterval (I i) (a i) (b i)) (hz : 0 < ζ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (intermediate : UnitaryTuple q → UnitaryExcludedFrame)
    (hint : ∀ᶠ L : ℝ in atTop, ∀ X, UnitaryMargins ℓ (ζ / 2) (exp L) X →
      ∀ J : UnitaryTuple q, unitaryFree q J →
        (unitaryTupleNorm q J : ℝ) ≤ 2 ^ Fintype.card ι * unitaryVolume X →
        (intermediate J).Bounds L P Q) :
    ∃ R : ℝ, 0 ≤ R ∧
      (∀ L : ℝ, 1 ≤ L → ∀ (W : UnitaryMarkWindows K S α) (r : UnitaryMarkCells W mesh)
        (A : UnitaryTuple q) (c : UnitaryLabels q) (X : ι → ℝ),
        UnitaryMargins ℓ ζ (exp L) (unitaryDivScale q A X) →
        ∀ (terminal : (α → ℝ × κ) → UnitaryTuple q → UnitaryExcludedFrame),
          (∀ x : UnitaryMarkChoice W, ∀ J ∈ (unitaryBoxes q I (unitaryDivClass q A c)
            (unitaryMarkMeshScale W mesh q A X r x)).filter (unitaryFree q),
            (terminal (unitaryFinalIndex mesh W r x) J).Bounds L P Q) →
          ∀ x : UnitaryMarkChoice W, ∀ J ∈ (unitaryBoxes q I (unitaryDivClass q A c)
            (unitaryMarkMeshScale W mesh q A X r x)).filter (unitaryFree q),
            let m := unitaryExcludedInteger q states (terminal (unitaryFinalIndex mesh W r x) J) J
            0 < m ∧ (m : ℝ) ≤ exp (R * L) ∧ unitaryTupleNorm q J ∣ m) ∧
      (∀ᶠ L : ℝ in atTop, ∀ X, UnitaryMargins ℓ (ζ / 2) (exp L) X →
        ∀ J : UnitaryTuple q, unitaryFree q J →
          (unitaryTupleNorm q J : ℝ) ≤ 2 ^ Fintype.card ι * unitaryVolume X →
          ((unitaryExcludedInteger q states (intermediate J) J).primeFactors.card : ℝ) ≤
            R * L / log 2) := by
  let D := (Fintype.card ι : ℝ) * (1 / (ζ / 2) + log 2)
  have ht : 1 ≤ ∏ p ∈ states, (p : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast (show 0 < ∏ p ∈ states, p from Finset.prod_pos fun p h ↦ (hs p h).pos)
  have hD : 0 ≤ D := mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (one_div_nonneg.mpr (half_pos hz).le) (log_nonneg (by norm_num)))
  refine ⟨D + P + Q + log (∏ p ∈ states, (p : ℝ)), by
    exact add_nonneg (add_nonneg (add_nonneg hD hP) hQ) (log_nonneg ht), ?_, ?_⟩
  · intro L hL W r A c X hx terminal ht' x J hJ
    have hn := unitary_mark_final_norm q I ℓ mesh W r hi hL A c X hx x J hJ
    have hn' : (unitaryTupleNorm q J : ℝ) ≤ exp (D * L) := by
      refine hn.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hL)))
      exact mul_le_mul_of_nonneg_left (add_le_add_right
        (one_div_le_one_div_of_le (half_pos hz) (half_le_self hz.le)) _) (Nat.cast_nonneg _)
    have h := unitary_excluded_support q states hs _ J hL hn' (ht' x J hJ)
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · filter_upwards [hint, eventually_ge_atTop (1 : ℝ)] with L hL h₁
    intro X hx J hf hn
    have hn' : (unitaryTupleNorm q J : ℝ) ≤ exp (D * L) := by
      refine hn.trans ?_
      rw [unitaryVolume, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib,
        show D = (Fintype.card ι : ℝ) * (1 / (ζ / 2) + log 2) from rfl, mul_assoc, exp_nat_mul,
        ← Finset.card_univ, ← Finset.prod_const]
      refine Finset.prod_le_prod (fun i _ ↦ mul_nonneg zero_le_two
        ((rpow_pos_of_pos (exp_pos L) (ζ / 2)).le.trans (hx.1 i).1)) fun i _ ↦ ?_
      calc
        2 * X i ≤ exp (log 2 * L) * (exp L) ^ (1 / (ζ / 2)) :=
          mul_le_mul ((exp_log (by norm_num : (0 : ℝ) < 2)).symm.trans_le
            (exp_le_exp.mpr (le_mul_of_one_le_right (log_nonneg (by norm_num)) h₁)))
            (hx.1 i).2 ((rpow_pos_of_pos (exp_pos L) (ζ / 2)).le.trans (hx.1 i).1)
            (exp_pos _).le
        _ = exp ((1 / (ζ / 2) + log 2) * L) := by
          rw [rpow_def_of_pos (exp_pos L), log_exp, add_mul, exp_add, mul_comm L, mul_comm]
    exact (unitary_excluded_support q states hs _ J h₁ hn' (hL X hx J hf hn)).2.2.2.2

end Manin
