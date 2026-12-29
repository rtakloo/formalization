import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Manuscript v1.tex §29, lines 6935–6939. The standard polynomial
bound for the full adjoint L-function: boundedness on `Re s = 2`, the
degree-three functional equation on `Re s = -1` and Phragmén–Lindelöf on
the intervening strip give a bound polynomial in the analytic conductor
and the height. The output is the `K^G` growth hypothesis of
HilbertAdjointDensityRow on `7/8 ≤ Re s ≤ 2`, `|Im s| ≤ 2 (log K)^2`.

External inputs, stated as hypotheses: the functional equation on the
line `Re s = -1` in quotient form `f(s) = ε Q^(1/2-s) ρ(s) f'(1-s)` with
`ρ(s) = γ'(1-s)/γ(s)` (holomorphic on that line; the gamma pole at
`s = -1` is not used), the Stirling bound for `ρ` on `Re s = -1`, the bound on `Re s = 2` for the function and its dual, and
finite order in the strip (in the form used by Mathlib's
`PhragmenLindelof.vertical_strip`). -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Set Real Filter Topology Asymptotics

/-- Left edge: the functional equation on the line `Re s = -1` in quotient form
`f(s) = ε Q^(1/2-s) ρ(s) f'(1-s)`, where `ρ(s) = γ'(1-s)/γ(s)` is the gamma quotient
(holomorphic on the line, with the trivial zero at `s = -1`), the Stirling bound for `ρ`
and the bound `A` for the dual on `Re s = 2`. -/
theorem adjoint_left_edge (f f' ρ : ℂ → ℂ) (ε : ℂ) (hε : ‖ε‖ = 1)
    (Q A C : ℝ) (hQ : 0 < Q) (M : ℕ)
    (fe : ∀ s : ℂ, s.re = -1 → f s = ε * (Q:ℂ)^(1/2 - s) * ρ s * f' (1-s))
    (hA : ∀ z : ℂ, z.re = 2 → ‖f' z‖ ≤ A)
    (stirling : ∀ s : ℂ, s.re = -1 → ‖ρ s‖ ≤ C * (2+|s.im|)^M)
    (s : ℂ) (hs : s.re = -1) :
    ‖f s‖ ≤ A * C * Q^(3/2:ℝ) * (2+|s.im|)^M := by
  have hst := stirling s hs
  have r1 : (1/2 - s).re = (3/2:ℝ) := by
    rw [Complex.sub_re,hs,show (1/2:ℂ) = ((1/2:ℝ):ℂ) by push_cast; ring,Complex.ofReal_re]
    norm_num
  have h2 : (1 - s).re = 2 := by rw [Complex.sub_re,Complex.one_re,hs]; norm_num
  rw [fe s hs,norm_mul,norm_mul,norm_mul,hε,one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hQ,r1]
  have up : ‖ρ s‖ * ‖f' (1-s)‖ ≤ (C * (2+|s.im|)^M) * A :=
    mul_le_mul hst (hA _ h2) (norm_nonneg _) ((norm_nonneg _).trans hst)
  have q0 : 0 ≤ Q^(3/2:ℝ) := Real.rpow_nonneg hQ.le _
  calc Q^(3/2:ℝ) * ‖ρ s‖ * ‖f' (1-s)‖ = Q^(3/2:ℝ) * (‖ρ s‖ * ‖f' (1-s)‖) := by ring
    _ ≤ Q^(3/2:ℝ) * ((C * (2+|s.im|)^M) * A) := mul_le_mul_of_nonneg_left up q0
    _ = A * C * Q^(3/2:ℝ) * (2+|s.im|)^M := by ring

/-- Phragmén–Lindelöf on `-1 ≤ Re s ≤ 2` applied to `f(s)/(s+3)^M`. -/
theorem adjoint_strip_convexity (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (A B : ℝ) (M : ℕ)
    (order : ∃ c < π/3, ∃ B₁, f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓
      𝓟 (Complex.re ⁻¹' Ioo (-1) 2)] fun z => Real.exp (B₁ * Real.exp (c * |z.im|)))
    (right : ∀ z : ℂ, z.re = 2 → ‖f z‖ ≤ A)
    (left : ∀ z : ℂ, z.re = -1 → ‖f z‖ ≤ B * (2+|z.im|)^M)
    (z : ℂ) (h1 : -1 ≤ z.re) (h2 : z.re ≤ 2) :
    ‖f z‖ ≤ max A (B * 2^M) * (5+|z.im|)^M := by
  have low (w : ℂ) (hw : -1 ≤ w.re) : 2 ≤ ‖w+3‖ := by
    have h := Complex.abs_re_le_norm (w+3)
    have e : (w+3).re = w.re + 3 := by simp
    rw [e] at h
    linarith [le_abs_self (w.re+3)]
  have ne (w : ℂ) (hw : -1 ≤ w.re) : (w+3)^M ≠ 0 :=
    pow_ne_zero _ (norm_pos_iff.mp (by linarith [low w hw]))
  let g : ℂ → ℂ := fun w => f w / (w+3)^M
  have gn (w : ℂ) : ‖g w‖ = ‖f w‖ / ‖w+3‖^M := by
    simp only [g]; rw [norm_div,norm_pow]
  have sub : closure (Complex.re ⁻¹' Ioo (-1:ℝ) 2) ⊆ {w : ℂ | -1 ≤ w.re} := by
    refine closure_minimal (fun w hw => (mem_Ioo.mp hw).1.le) ?_
    exact isClosed_Ici.preimage Complex.continuous_re
  have gd : DiffContOnCl ℂ g (Complex.re ⁻¹' Ioo (-1:ℝ) 2) := by
    refine DifferentiableOn.diffContOnCl fun w hw => ?_
    exact ((hf w).div ((differentiableAt_id.add_const (3:ℂ)).pow M)
      (ne w (sub hw))).differentiableWithinAt
  have gO : ∃ c < π/(2-(-1)), ∃ B₁, g =O[comap (_root_.abs ∘ Complex.im) atTop ⊓
      𝓟 (Complex.re ⁻¹' Ioo (-1) 2)] fun z => Real.exp (B₁ * Real.exp (c * |z.im|)) := by
    obtain ⟨c,hc,B₁,hO⟩ := order
    refine ⟨c,by rw [show (2:ℝ)-(-1) = 3 by norm_num]; exact hc,B₁,IsBigO.trans ?_ hO⟩
    refine IsBigO.of_bound 1 (eventually_inf_principal.mpr (Eventually.of_forall fun w hw => ?_))
    rw [gn,one_mul]
    exact div_le_self (norm_nonneg _)
      (one_le_pow₀ (by linarith [low w (mem_Ioo.mp hw).1.le]))
  have hA : 0 ≤ A := (norm_nonneg _).trans (right 2 (by simp))
  have ga (w : ℂ) (hw : w.re = -1) : ‖g w‖ ≤ max A (B * 2^M) := by
    refine le_trans ?_ (le_max_right _ _)
    have hl := low w hw.ge
    have him := Complex.abs_im_le_norm (w+3)
    have e : (w+3).im = w.im := by simp
    rw [e] at him
    have t0 : 0 ≤ |w.im| := abs_nonneg _
    have hp : 0 < ‖w+3‖^M := pow_pos (by linarith) _
    rw [gn,div_le_iff₀ hp]
    refine (left w hw).trans ?_
    have hB : 0 ≤ B := by
      have h := (norm_nonneg _).trans (left w hw)
      by_contra hneg
      have : B * (2+|w.im|)^M < 0 := mul_neg_of_neg_of_pos (not_le.mp hneg) (by positivity)
      linarith
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (by linarith) M) hB
  have gb (w : ℂ) (hw : w.re = 2) : ‖g w‖ ≤ max A (B * 2^M) := by
    refine le_trans ?_ (le_max_left _ _)
    rw [gn]
    exact (div_le_self (norm_nonneg _)
      (one_le_pow₀ (by linarith [low w (by linarith)]))).trans (right w hw)
  have main := PhragmenLindelof.vertical_strip gd gO ga gb h1 h2
  have hl := low z h1
  have up : ‖z+3‖ ≤ 5 + |z.im| := by
    have h := Complex.norm_le_abs_re_add_abs_im (z+3)
    have e1 : (z+3).re = z.re + 3 := by simp
    have e2 : (z+3).im = z.im := by simp
    rw [e1,e2] at h
    have : |z.re + 3| ≤ 5 := abs_le.mpr ⟨by linarith,by linarith⟩
    linarith
  have hp : 0 < ‖z+3‖^M := pow_pos (by linarith) _
  rw [gn,div_le_iff₀ hp] at main
  refine main.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith) up M) (hA.trans (le_max_left _ _)))

/-- The growth hypothesis of HilbertAdjointDensityRow: for analytic conductor `Q ≤ K^3`
the full function is at most `K^(2M+7)` on `7/8 ≤ Re s ≤ 2`, `|Im s| ≤ 2 (log K)^2`. -/
theorem adjoint_convexity_power (f f' ρ : ℂ → ℂ) (hf : Differentiable ℂ f)
    (ε : ℂ) (hε : ‖ε‖ = 1) (Q A C K : ℝ) (M : ℕ)
    (hQ : 1 ≤ Q) (hK : 3 ≤ K) (cap : Q ≤ K^3)
    (large : A * max 1 C * 6^M ≤ K)
    (fe : ∀ s : ℂ, s.re = -1 → f s = ε * (Q:ℂ)^(1/2 - s) * ρ s * f' (1-s))
    (right : ∀ z : ℂ, z.re = 2 → ‖f z‖ ≤ A)
    (right' : ∀ z : ℂ, z.re = 2 → ‖f' z‖ ≤ A)
    (stirling : ∀ s : ℂ, s.re = -1 → ‖ρ s‖ ≤ C * (2+|s.im|)^M)
    (order : ∃ c < π/3, ∃ B₁, f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓
      𝓟 (Complex.re ⁻¹' Ioo (-1) 2)] fun z => Real.exp (B₁ * Real.exp (c * |z.im|)))
    (z : ℂ) (h1 : 7/8 ≤ z.re) (h2 : z.re ≤ 2) (ht : |z.im| ≤ 2 * Real.log K^2) :
    ‖f z‖ ≤ K^((2*M+7:ℕ):ℝ) := by
  have hQ0 : 0 < Q := by linarith
  have h := adjoint_strip_convexity f hf A (A*C*Q^(3/2:ℝ)) M order right
    (fun w hw => adjoint_left_edge f f' ρ ε hε Q A C hQ0 M fe right' stirling w hw)
    z (by linarith) h2
  have hA : 0 ≤ A := (norm_nonneg _).trans (right 2 (by simp))
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have q6 : Q^(3/2:ℝ) ≤ K^6 := by
    have a : Q^(3/2:ℝ) ≤ Q^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le hQ (by norm_num)
    rw [Real.rpow_two] at a
    have b : Q^2 ≤ (K^3)^2 := pow_le_pow_left₀ hQ0.le cap 2
    exact a.trans (b.trans_eq (by ring))
  have m1 : 1 ≤ max 1 C := le_max_left _ _
  have q0 : 0 ≤ Q^(3/2:ℝ) := Real.rpow_nonneg hQ0.le _
  have k6 : 1 ≤ K^6 := one_le_pow₀ hK1
  have two : (1:ℝ) ≤ 2^M := one_le_pow₀ (by norm_num)
  have mx : max A (A*C*Q^(3/2:ℝ)*2^M) ≤ A * max 1 C * K^6 * 2^M := by
    refine max_le ?_ ?_
    · calc A = A * 1 * 1 * 1 := by ring
        _ ≤ A * max 1 C * K^6 * 2^M := by gcongr
    · have c1 : C ≤ max 1 C := le_max_right _ _
      gcongr
  have lg : Real.log K ≤ K := (Real.log_le_sub_one_of_pos hK0).trans (by linarith)
  have lg0 : 0 ≤ Real.log K := Real.log_nonneg hK1
  have ht' : 5 + |z.im| ≤ 3 * K^2 := by
    have : Real.log K^2 ≤ K^2 := pow_le_pow_left₀ lg0 lg 2
    nlinarith
  have pw : (5 + |z.im|)^M ≤ 3^M * K^(2*M) := by
    rw [pow_mul,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) ht' M
  have mx0 : 0 ≤ A * max 1 C * K^6 * 2^M := by positivity
  rw [Real.rpow_natCast]
  calc ‖f z‖ ≤ max A (A*C*Q^(3/2:ℝ)*2^M) * (5+|z.im|)^M := h
    _ ≤ (A * max 1 C * K^6 * 2^M) * (3^M * K^(2*M)) :=
        mul_le_mul mx pw (by positivity) mx0
    _ = (A * max 1 C * 6^M) * K^(2*M+6) := by
        rw [show (6:ℝ) = 2*3 by norm_num,mul_pow]; ring
    _ ≤ K * K^(2*M+6) := mul_le_mul_of_nonneg_right large (by positivity)
    _ = K^(2*M+7) := by ring

end QuadraticTwists.Hilbert.Hecke
