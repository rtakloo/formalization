import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Defs

/-! Provisional A145. arXiv:2612.37749v1, §28, lines 6571–6588 and
6697–6740, and §32, lines 7396–7402 and 7449–7459.
The logarithmic sizes of the coefficient box and the evaluation group
give the two bounds for A142. The total degree bound for A143 uses the
same degree cutoff and a common bound on the number of records.
The matrix entries, evaluation maps, prime count and geometric degree
comparison are inputs. -/

namespace Manin

open Filter Real
open scoped Classical

/-- The last coordinate supplies the missing degree of each monomial.
A multiset of size `l` on `n + 1` variables records the homogenized exponents. -/
theorem unitary_interpolation_monomials (n l : ℕ) :
    ((l : ℝ) + 1) ^ n / n.factorial ≤ (Fintype.card (Sym (Fin (n + 1)) l) : ℝ) := by
  rw [Sym.card_sym_eq_choose, Fintype.card_fin, show n + 1 + l - 1 = n + l by omega,
    ← Nat.choose_symm_add]
  simpa only [show n + l + 1 - n = l + 1 by omega, Nat.cast_add, Nat.cast_one] using
    (Nat.pow_le_choose (α := ℝ) n (n + l))

/-- With `L = log B` and `l = ⌊Q / L²⌋`, the coefficient box includes both
endpoints of the integer interval. The constant depends only on the dimension. -/
theorem unitary_interpolation_box {ι : Type} [Fintype ι] {L Q : ℝ} (n : ℕ)
    (hL : 1 ≤ L) (hQ : 0 ≤ Q)
    (hmono : ((⌊Q / L ^ 2⌋₊ : ℝ) + 1) ^ n / n.factorial ≤ (Fintype.card ι : ℝ)) :
    (1 / (n.factorial : ℝ)) * Q ^ (n + 1) / L ^ (2 * n + 1) ≤
      log ((⌊exp (Q / L)⌋₊ + 1 : ℕ) : ℝ) * Fintype.card ι := by
  have hl := zero_lt_one.trans_le hL
  have hm : Q / L ≤ log ((⌊exp (Q / L)⌋₊ + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (le_log_iff_exp_le (by positivity)).mpr (Nat.lt_floor_add_one _).le
  have hc : (Q / L ^ 2) ^ n / n.factorial ≤ (Fintype.card ι : ℝ) :=
    (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (Nat.lt_floor_add_one _).le n)
      (Nat.cast_nonneg _)).trans hmono
  calc
    _ = Q / L * ((Q / L ^ 2) ^ n / n.factorial) := by
      rw [pow_succ Q, pow_succ L, pow_mul L, div_pow]
      ring
    _ ≤ _ := mul_le_mul hm hc (by positivity) ((div_nonneg hQ hl.le).trans hm)

/-- The evaluation group has one coordinate per prescribed point at each
selected prime. Its size is a product of prime powers, including empty lists. -/
theorem unitary_interpolation_lists {T : Finset ℕ} (Ω : T → Type)
    [∀ p, Fintype (Ω p)] [∀ p : T, NeZero p.val] {C L Q : ℝ} (n : ℕ)
    (hC : 0 ≤ C) (hL : 1 ≤ L) (hQ : 2 ≤ Q) (hp : ∀ p : T, (p.val : ℝ) < 2 * Q)
    (hT : (T.card : ℝ) ≤ C * Q / log Q)
    (hΩ : ∀ p, (Fintype.card (Ω p) : ℝ) ≤ C * (2 * Q) ^ n / L ^ (2 * n + 4)) :
    log (Fintype.card (∀ p : T, Ω p → ZMod p.val) : ℝ) ≤
      (2 ^ (n + 1) * C ^ 2) * Q ^ (n + 1) / L ^ (2 * n + 4) := by
  have hl := zero_lt_one.trans_le hL
  have hq : 1 < Q := lt_of_lt_of_le one_lt_two hQ
  have hlog := log_pos hq
  have htwo : log (2 * Q) ≤ 2 * log Q := by
    rw [log_mul (by norm_num) (zero_lt_one.trans hq).ne', two_mul]
    exact add_le_add_right (log_le_log (by norm_num) hQ) _
  have hpos (p : T) : 0 < (p.val : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [Fintype.card_pi]
  simp only [Fintype.card_fun, ZMod.card, Nat.cast_prod, Nat.cast_pow]
  rw [log_prod _ _ (fun p _ ↦ (pow_pos (hpos p) _).ne')]
  calc
    _ ≤ ∑ _p : T, C * (2 * Q) ^ n / L ^ (2 * n + 4) * (2 * log Q) := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [log_pow]
      exact mul_le_mul (hΩ p) ((log_le_log (hpos p) (hp p).le).trans htwo)
        (log_nonneg (Nat.one_le_cast.mpr (Nat.succ_le_of_lt (NeZero.pos p.val)))) (by positivity)
    _ ≤ C * Q / log Q * (C * (2 * Q) ^ n / L ^ (2 * n + 4) * (2 * log Q)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hT (by positivity)
    _ = _ := by
      rw [mul_pow, pow_succ (2 : ℝ), pow_succ Q]
      field_simp
      ring

/-- The common threshold absorbs the fixed per-section factor. The other
two thirds of the exponent pay for the number of records and the degree cutoff. -/
theorem unitary_interpolation_degree {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ {A : Type} [Fintype A] {L Q : ℝ}, 1 ≤ L → 0 ≤ Q →
      Q ≤ R ^ (ε / 3) → (Fintype.card A : ℝ) ≤ R ^ (ε / 3) →
      ∀ degree : A → ℕ, (∀ r, (degree r : ℝ) ≤ K * ⌊Q / L ^ 2⌋₊) →
        (∑ r, (degree r : ℝ)) ≤ R ^ ε := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (show 0 < ε / 3 by positivity)).eventually (eventually_ge_atTop K)]
    with R hR hfactor
  intro A _ L Q hL hQ hcut hrecords degree hdegree
  have hl : (⌊Q / L ^ 2⌋₊ : ℝ) ≤ Q :=
    (Nat.floor_le (by positivity)).trans (div_le_self hQ (one_le_pow₀ hL))
  calc
    _ ≤ ∑ _r : A, K * Q := Finset.sum_le_sum fun r _ ↦
      (hdegree r).trans (mul_le_mul_of_nonneg_left hl hK)
    _ = (Fintype.card A : ℝ) * (K * Q) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ R ^ (ε / 3) * (R ^ (ε / 3) * R ^ (ε / 3)) :=
      mul_le_mul hrecords (mul_le_mul hfactor hcut hQ (by positivity))
        (mul_nonneg hK hQ) (by positivity)
    _ = R ^ ε := by rw [← rpow_add hR, ← rpow_add hR]; ring_nf

end Manin
