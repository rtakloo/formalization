import QuadraticTwists.ResonatorWindow

/-! # Local resonator coefficients at the agreement primes -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Large
open Real Filter Topology Finset Sieve TraceError Resonance
variable (P : Pair) (t M Y : ℝ)

theorem active_values {p : ℕ} (h : ψ P p = 1) :
    (P.D₁.value p).re ^ 2 = 1 ∧ (P.D₁.value p).re * (P.D₂.value p).re = 1 := by
  have he : P.D₁.value p * P.D₂.value p = 1 := by
    rw [← MixedCharacter.value,MixedCharacter.real_cast,← analytic_value P ∅ (by simp)]
    exact h
  have hu : IsUnit (p : ZMod P.D₁.q) := by
    by_contra hn
    rw [Twist.value,P.D₁.χ.map_nonunit hn,zero_mul] at he
    exact zero_ne_one he
  have hs : P.D₁.value p ^ 2 = 1 := by
    rw [Twist.value,← MulChar.pow_apply' P.D₁.χ (by norm_num : 2 ≠ (0:ℕ)),
      P.D₁.quadratic,MulChar.one_apply hu]
  rw [FirstMoment.chi_real P.D₁ p] at hs he
  rw [FirstMoment.chi_real P.D₂ p] at he
  exact ⟨by exact_mod_cast hs,by exact_mod_cast he⟩

theorem window_pos (p : ↥(window P t M)) : 1 < (p.val:ℝ) := by
  exact_mod_cast (in_window P p.property).1.one_lt

def gain (p : ℕ) := Y * reciprocal p
def amp (p : ℕ) := Y / (√(p:ℝ) * log p)
def signed (p : ℕ) := amp Y p * (P.D₁.value p).re

theorem amp_sq (p : ℕ) : (amp Y p)^2 = Y * gain Y p / log p := by
  rw [amp,div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),gain,reciprocal]
  simp only [← mul_div_assoc,div_div_eq_mul_div,mul_one,sq,mul_assoc]
  ring

def table (hY : 0 ≤ Y) : Table where
  S := window P t M
  hp _ h := (in_window P h).1
  P := {
    u := fun p => gain Y p.val
    g := fun p => amp Y p.val
    ℓ := fun p => log p.val
    u0 := by
      intro p
      have hp := window_pos P t M p
      have hl := Real.log_pos hp
      unfold gain reciprocal
      positivity
    ℓ0 := fun p => (Real.log_pos (window_pos P t M p)).le
  }
  w := fun p => signed P Y p.val
  squares := by
    intro p
    rw [signed,mul_pow,(active_values P (in_window P p.property).2.1).1,mul_one]
  logs _ := rfl

variable (hY : 0 ≤ Y)

theorem table_fit : (table P t M Y hY).fit P := by
  have he (p : ℕ) (z : ℝ) (hz : (P.D₁.value p).re * z = 1) :
      signed P Y p * (z / √(p:ℝ)) = gain Y p := by
    rw [signed,amp,gain,reciprocal,← mul_div_assoc,mul_assoc,hz,mul_one,
      div_div,mul_right_comm (√(p:ℝ)),← sq,Real.sq_sqrt (Nat.cast_nonneg _),← mul_div_assoc,mul_one]
  constructor <;> intro p
  · exact he p.val _ (by rw [← sq]; exact (active_values P (in_window P p.property).2.1).1)
  · exact he p.val _ (active_values P (in_window P p.property).2.1).2

theorem table_identity (p : ↥(table P t M Y hY).S) :
    0 < (table P t M Y hY).P.ℓ p ∧
    ((table P t M Y hY).P.g p)^2 = Y * (table P t M Y hY).P.u p /
      (table P t M Y hY).P.ℓ p :=
  ⟨Real.log_pos (window_pos P t M p),amp_sq Y p.val⟩

theorem table_sum : ∑ p, (table P t M Y hY).P.u p = Y * size P t M := by
  change (∑ p : ↥(window P t M), gain Y p.val) = _
  rw [sum_coe_sort (window P t M) (gain Y),size,mul_sum]
  rfl

theorem table_cost :
    (table P t M Y hY).cost * t ≤ Y * (∑ p, (table P t M Y hY).P.u p) := by
  rw [Table.cost,sum_mul,mul_sum]
  apply sum_le_sum
  intro p _
  obtain ⟨hl,he⟩ := table_identity P t M Y hY p
  exact (mul_le_mul_of_nonneg_left (in_window P p.property).2.2.2.1.le (sq_nonneg _)).trans_eq
    ((eq_div_iff hl.ne').mp he)

theorem table_weight :
    (∑ p, (table P t M Y hY).P.u p * (table P t M Y hY).P.ℓ p) ≤
      M*t * (∑ p, (table P t M Y hY).P.u p) := by
  rw [mul_comm (M*t),sum_mul]
  exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
    (in_window P p.property).2.2.2.2 ((table P t M Y hY).P.u0 p)

end QuadraticTwists.Arithmetic.Large
