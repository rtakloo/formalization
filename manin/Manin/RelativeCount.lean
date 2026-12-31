import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Data.Fintype.Units
import Mathlib.Data.Real.Basic

/-! Proposition 9.2, Step 1. A nonzero polynomial after clearing the
Laurent denominators bounds the excluded parameters on a split torus. -/

namespace Manin

variable {K : Type*} [Field K] {d : ℕ}

/-- In dimension zero the sole parameter cannot be excluded. -/
theorem relative_bad_dim_zero {P : MvPolynomial (Fin 0) K} (hp : P ≠ 0)
    {Q : (Fin 0 → Kˣ) → K}
    (hQ : ∀ b, Q b = 0 → MvPolynomial.eval (fun i => (b i : K)) P = 0)
    (b : Fin 0 → Kˣ) : Q b ≠ 0 := by
  intro hb
  have hz := hQ b hb
  rw [P.eq_C_of_isEmpty, MvPolynomial.eval_C] at hz
  exact hp (P.eq_C_of_isEmpty.trans (by rw [hz, map_zero]))

variable [Fintype K] [DecidableEq K]

/-- The cross-multiplied estimate also applies to the empty tuple. -/
theorem relative_bad_count {P : MvPolynomial (Fin d) K} (hp : P ≠ 0)
    {Q : (Fin d → Kˣ) → K}
    (hQ : ∀ b, Q b = 0 → MvPolynomial.eval (fun i => (b i : K)) P = 0) :
    (Finset.univ.filter (fun b => Q b = 0)).card * Fintype.card Kˣ ≤
      P.totalDegree * Fintype.card (Fin d → Kˣ) := by
  let S := Finset.univ.erase (0 : K)
  have hs : S.card = Fintype.card Kˣ := by
    rw [Fintype.card_units]
    exact (Finset.card_erase_of_mem (Finset.mem_univ (0 : K))).trans
      (by rw [Finset.card_univ])
  let B := (Fintype.piFinset (fun _ : Fin d => S)).filter
    (fun x => MvPolynomial.eval x P = 0)
  have hinj : (Finset.univ.filter (fun b => Q b = 0)).card ≤ B.card := by
    refine Finset.card_le_card_of_injOn (fun (b : Fin d → Kˣ) i => (b i : K)) ?_ ?_
    · intro b hb
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, hQ b (Finset.mem_filter.mp hb).2⟩
      exact fun i => Finset.mem_erase.mpr ⟨(b i).ne_zero, Finset.mem_univ _⟩
    · intro b _ b' _ h
      exact funext fun i => Units.ext (congrFun h i)
  have hspos : 0 < (S.card : ℚ≥0) := by rw [hs]; exact Nat.cast_pos.mpr Fintype.card_pos
  have hsz := (div_le_div_iff₀ (pow_pos hspos d) hspos).mp
    (MvPolynomial.schwartz_zippel_totalDegree hp S)
  have hgrid : B.card * S.card ≤ P.totalDegree * S.card ^ d := by
    rw [← Nat.cast_le (α := ℚ≥0), Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
    exact hsz
  rw [Fintype.card_fun, Fintype.card_fin, ← hs]
  exact (Nat.mul_le_mul_right _ hinj).trans hgrid

theorem relative_bad_fraction {P : MvPolynomial (Fin d) K} (hp : P ≠ 0)
    {Q : (Fin d → Kˣ) → K}
    (hQ : ∀ b, Q b = 0 → MvPolynomial.eval (fun i => (b i : K)) P = 0) :
    ((Finset.univ.filter (fun b => Q b = 0)).card : ℝ) / Fintype.card (Fin d → Kˣ) ≤
      (P.totalDegree : ℝ) / ((Fintype.card K : ℝ) - 1) := by
  have hu : (Fintype.card K : ℝ) - 1 = (Fintype.card Kˣ : ℝ) := by
    rw [Fintype.card_units, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have ha : 0 < (Fintype.card (Fin d → Kˣ) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hb : 0 < (Fintype.card Kˣ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [hu, div_le_div_iff₀ ha hb, ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le]
  exact relative_bad_count hp hQ

/-- In positive dimension this gives at most degree times (q - 1)^(dimension - 1). -/
theorem relative_bad_card {P : MvPolynomial (Fin (d+1)) K} (hp : P ≠ 0)
    {Q : (Fin (d+1) → Kˣ) → K}
    (hQ : ∀ b, Q b = 0 → MvPolynomial.eval (fun i => (b i : K)) P = 0) :
    (Finset.univ.filter (fun b => Q b = 0)).card ≤
      P.totalDegree * (Fintype.card K - 1) ^ d := by
  have h := relative_bad_count hp hQ
  rw [Fintype.card_fun, Fintype.card_fin, pow_succ, ← mul_assoc] at h
  rw [← Fintype.card_units]
  exact Nat.le_of_mul_le_mul_right h Fintype.card_pos

end Manin
