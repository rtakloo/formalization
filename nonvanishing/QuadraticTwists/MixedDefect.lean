import QuadraticTwists.MixedEntry

/-! # Uniform estimate for the local mixed Euler correction

The two mixed polynomials have the same linear term after multiplication
by the local factor. Only shifts by powers up to the third are needed. -/

noncomputable section
namespace QuadraticTwists.MixedSeries
open Real

private theorem combine_abs {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) :
    |x*y| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem sum_abs {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) :
    |x+y| ≤ A+B := (abs_add_le _ _).trans (add_le_add hx hy)

private theorem diff_abs {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) :
    |x-y| ≤ A+B := (abs_sub _ _).trans (add_le_add hx hy)

private theorem contract_abs {x y B : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ B) :
    |x*y| ≤ B := (combine_abs hx hy).trans_eq (one_mul _)

private theorem local_coeffs {p e : ℝ} (hp : 2 ≤ p) (he : |e| ≤ 1) :
    let q := 1/p
    let c := (1-e)/(p-1)
    let d := ((p-2)*e+1)/(p-1)^2
    |q| ≤ 1 ∧ |c| ≤ 4*q ∧ |d| ≤ 6*q ∧
    |c - (1-e)*q| ≤ 4*q^2 ∧ |d - e*q| ≤ 10*q^2 := by
  intro q c d
  let r := 1 / (p-1)
  have hp' : 0 < p := by linarith
  have hp1 : 0 < p-1 := by linarith
  have hq : 0 < q := by unfold q; positivity
  have hr : 0 < r := by unfold r; positivity
  have hrq : |r| ≤ 2*q := by
    rw [abs_of_pos hr]
    rw [show 2*q = 2/p by unfold q; ring]
    exact (div_le_div_iff₀ hp1 hp').mpr (by linarith)
  have hr1 : |r| ≤ 1 := by
    rw [abs_of_pos hr]
    exact (div_le_one hp1).mpr (by linarith)
  have hc : |c| ≤ 4*q := by
    rw [show c = (1-e)*r by unfold c r; ring]
    exact (combine_abs (diff_abs (show |(1:ℝ)| ≤ 1 by simp) he) hrq).trans_eq (by ring)
  have hd : d = e*r + c*r := by
    unfold d c r
    field_simp
    ring
  refine ⟨by rw [abs_of_pos hq]; exact (div_le_one hp').mpr (by linarith), hc, ?_, ?_, ?_⟩
  · rw [hd, mul_comm c r]
    exact (sum_abs (contract_abs he hrq) (contract_abs hr1 hc)).trans_eq (by ring)
  · rw [show c - (1-e)*q = c*q by unfold c q; field_simp; ring]
    exact (combine_abs hc (abs_of_pos hq).le).trans_eq (by ring)
  · rw [show d - e*q = e*(q*r) + c*r by rw [hd]; unfold r q; field_simp; ring]
    exact (sum_abs (contract_abs he (combine_abs (abs_of_pos hq).le hrq))
      (combine_abs hc hrq)).trans_eq (by ring)

private def grid (X a p : ℝ) (i : ℕ) := X / (a*p^i)

private theorem grid_step (X a p : ℝ) (i : ℕ) :
    grid X a p (i+1) = grid X a p i / p := by
  rw [grid, grid, pow_succ, ← mul_assoc]
  simp only [div_eq_mul_inv,mul_inv]
  ring

private theorem grid_bound {X A p a b : ℝ} {f : Plane}
    (hp : 2 ≤ p) (hA : 0 ≤ A) (hf : Controlled X A f)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (i j : ℕ) (hi : i ≤ 3) (hj : j ≤ 3) :
    |f (grid X a p i) (grid X b p j)| ≤ A * (6*(1+log p)*(1+log a+log b)) := by
  have hp1 : 1 ≤ p := by linarith
  have hp' : 0 < p := by linarith
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  refine (hf _ _ (one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ hp1 (n := i)))
    (one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ hp1 (n := j)))).trans ?_
  apply mul_le_mul_of_nonneg_left _ hA
  rw [log_mul ha'.ne' (pow_pos hp' i).ne', log_mul hb'.ne' (pow_pos hp' j).ne',
    log_pow, log_pow]
  have hl := log_nonneg hp1
  have hla := log_nonneg ha
  have hlb := log_nonneg hb
  have hi' : (i : ℝ) ≤ 3 := by exact_mod_cast hi
  have hj' : (j : ℝ) ≤ 3 := by exact_mod_cast hj
  linarith only [hla, hlb, mul_le_mul_of_nonneg_right hi' hl, mul_le_mul_of_nonneg_right hj' hl,
    mul_nonneg hl hla, mul_nonneg hl hlb]

private def rem2 (p e : ℝ) (f : Plane) (x y : ℝ) :=
  f (x/p) (y/p) + e*(f (x/p/p) (y/p) + f (x/p) (y/p/p)) -
    e*((1/p)*f (x/p/p) (y/p/p))

private theorem rem2_bound {p e B X a b : ℝ} {f : Plane}
    (hq : |1/p| ≤ 1) (he : |e| ≤ 1)
    (hg : ∀ i j : ℕ, i ≤ 3 → j ≤ 3 → |f (grid X a p i) (grid X b p j)| ≤ B)
    (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) :
    |rem2 p e f (grid X a p i) (grid X b p j)| ≤ 4*B := by
  simp only [rem2, ← grid_step]
  exact (diff_abs (sum_abs (hg _ _ (by omega) (by omega))
    (contract_abs he (sum_abs (hg _ _ (by omega) (by omega)) (hg _ _ (by omega) (by omega)))))
    (contract_abs he (contract_abs hq (hg _ _ (by omega) (by omega))))).trans_eq (by ring)

private theorem num_diff {p e B X a b : ℝ} {f : Plane}
    (hp : 2 ≤ p) (he : |e| ≤ 1)
    (hg : ∀ i j : ℕ, i ≤ 3 → j ≤ 3 → |f (grid X a p i) (grid X b p j)| ≤ B)
    (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) :
    |num p e f (grid X a p i) (grid X b p j) - f (grid X a p i) (grid X b p j)| ≤
      7*(1/p)*B := by
  have hp' : 0 < p := by linarith
  have hq := (local_coeffs hp he).1
  have hx (x y : ℝ) : num p e f x y - f x y =
      (1/p)*((1/p)*rem2 p e f x y - (f (x/p) y + f x (y/p) + e*f (x/p) (y/p))) := by
    simp only [num, du, dv, dw, rem2, div_eq_mul_inv]
    ring
  rw [hx]
  simp only [← grid_step]
  exact (combine_abs (abs_of_pos (show 0 < 1/p by positivity)).le
    (diff_abs (contract_abs hq (rem2_bound hq he hg i j hi hj))
      (sum_abs (sum_abs (hg _ _ (by omega) (by omega)) (hg _ _ (by omega) (by omega)))
        (contract_abs he (hg _ _ (by omega) (by omega)))))).trans_eq (by ring)

private theorem defect_formula (p e : ℝ) (f : Plane) (x y : ℝ) :
    let q := 1/p
    let c := (1-e)/(p-1)
    let d := ((p-2)*e+1)/(p-1)^2
    patch p e (num p e f) x y - den p e f x y =
    (c-(1-e)*q)*(f (x/p) y + f x (y/p)) + (d-e*q)*f (x/p) (y/p) +
    q^2*(rem2 p e f x y - e*(e*f (x/p) (y/p))) +
    c*((num p e f (x/p) y - f (x/p) y) + (num p e f x (y/p) - f x (y/p))) +
    d*(num p e f (x/p) (y/p) - f (x/p) (y/p)) := by
  intro q c d
  have hn : num p e f x y - den p e f x y =
      -((1-e)*q)*(f (x/p) y + f x (y/p)) - e*q*f (x/p) (y/p) +
      q^2*(rem2 p e f x y - e*(e*f (x/p) (y/p))) := by
    simp only [num, den, du, dv, dw, q, rem2, div_eq_mul_inv]
    ring
  change num p e f x y + c*_ + d*_ - den p e f x y = _
  linear_combination hn

private theorem at_origin (X a p : ℝ) : X/a = grid X a p 0 := by simp [grid]

/-- Cancellation in the local correction gives a summable cost. -/
theorem patch_bound {p e A X : ℝ} {f : Plane}
    (hp : 2 ≤ p) (he : |e| ≤ 1) (hA : 0 ≤ A) (hf : Controlled X A f) :
    Controlled X (A*(1000/p^2)*(1+log p)) (patch p e (num p e f) - den p e f) := by
  intro a b ha hb
  have hg := grid_bound hp hA hf ha hb
  obtain ⟨hq, hc, hd, hc', hd'⟩ := local_coeffs hp he
  have hnum := num_diff hp he hg
  have ht := rem2_bound hq he hg 0 0 (by decide) (by decide)
  have h10 := hg 1 0 (by decide) (by decide)
  have h01 := hg 0 1 (by decide) (by decide)
  have h11 := hg 1 1 (by decide) (by decide)
  have h1 := combine_abs hc' (sum_abs h10 h01)
  have h2 := combine_abs hd' h11
  have h3 := combine_abs (abs_of_nonneg (sq_nonneg (1/p))).le
    (diff_abs ht (contract_abs he (contract_abs he h11)))
  have h4 := combine_abs hc (sum_abs (hnum 1 0 (by decide) (by decide))
    (hnum 0 1 (by decide) (by decide)))
  have h5 := combine_abs hd (hnum 1 1 (by decide) (by decide))
  change |patch p e (num p e f) (X/a) (X/b) - den p e f (X/a) (X/b)| ≤ _
  rw [at_origin X a p, at_origin X b p, defect_formula]
  simp only [← grid_step]
  refine (sum_abs (sum_abs (sum_abs (sum_abs h1 h2) h3) h4) h5).trans ?_
  have hl := log_nonneg (show 1 ≤ p by linarith)
  have hla := log_nonneg ha
  have hlb := log_nonneg hb
  calc
    _ = A*(726/p^2)*(1+log p)*(1+log a+log b) := by ring
    _ ≤ _ := by gcongr; norm_num

private theorem scale_bound {p e : ℝ} (hp : 2 ≤ p) (he : |e| ≤ 1) :
    |scale p e| ≤ 2 := by
  have hp' : 0 < p := by linarith
  have h1 : 0 < 1/p := by positivity
  have h2 : 1/p ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hp
  have h3 := (div_le_div_of_nonneg_right ((le_abs_self _).trans he) hp'.le).trans h2
  have h4 : 0 < 1-e/p := by linarith
  rw [scale, abs_div, abs_of_nonneg (sq_nonneg _), abs_of_pos h4, div_le_iff₀ h4]
  nlinarith

/-- At the finitely many excluded primes no summable decay is required. -/
theorem exclude_bound {p e A X : ℝ} {f : Plane}
    (hp : 2 ≤ p) (he : |e| ≤ 1) (hA : 0 ≤ A) (hf : Controlled X A f) :
    Controlled X (A*1000*(1+log p)) (num p e f - scale p e • den p e f) := by
  intro a b ha hb
  let B := A * (6*(1+log p)*(1+log a+log b))
  have hg := grid_bound hp hA hf ha hb
  have h00 := hg 0 0 (by decide) (by decide)
  have h10 := hg 1 0 (by decide) (by decide)
  have h01 := hg 0 1 (by decide) (by decide)
  have h11 := hg 1 1 (by decide) (by decide)
  have hq := (local_coeffs hp he).1
  have heq : |e/p| ≤ 1 := by
    rw [show e/p = e*(1/p) by ring]
    exact contract_abs he hq
  have hd : |den p e f (grid X a p 0) (grid X b p 0)| ≤ 4*B := by
    simp only [den, du, dv, ← grid_step]
    exact (diff_abs (diff_abs h00 (contract_abs heq h01))
      (contract_abs heq (diff_abs h10 (contract_abs heq h11)))).trans_eq (by unfold B; ring)
  have hl := log_nonneg (show 1 ≤ p by linarith)
  have hla := log_nonneg ha
  have hlb := log_nonneg hb
  have hB : 0 ≤ B := by unfold B; positivity
  have hn : |num p e f (grid X a p 0) (grid X b p 0)| ≤ 8*B := by
    have h := num_diff hp he hg 0 0 (by decide) (by decide)
    have h' := sum_abs h h00
    rw [sub_add_cancel] at h'
    refine h'.trans ?_
    change 7*(1/p)*B + B ≤ 8*B
    linarith [mul_le_mul_of_nonneg_right ((le_abs_self _).trans hq) hB]
  change |num p e f (X/a) (X/b) - scale p e * den p e f (X/a) (X/b)| ≤ _
  rw [at_origin X a p, at_origin X b p]
  refine (diff_abs hn (combine_abs (scale_bound hp he) hd)).trans ?_
  calc
    _ = A*96*(1+log p)*(1+log a+log b) := by unfold B; ring
    _ ≤ _ := by gcongr; norm_num

/-- The value at the origin of the local Euler correction is one. -/
theorem patch_constant {p e : ℝ} (hp : 2 ≤ p) (_he : |e| ≤ 1) (c : ℝ) :
    patch p e (num p e (fun _ _ => c)) = den p e (fun _ _ => c) := by
  funext x y
  have hp' : 0 < p := by linarith
  have h1 : 0 < p-1 := by linarith
  simp only [patch, num, den, du, dv, dw]
  field_simp
  ring

/-- The value at the origin when omitting a prime is the scalar factor. -/
theorem exclude_constant {p e : ℝ} (hp : 2 ≤ p) (he : |e| ≤ 1) (c : ℝ) :
    num p e (fun _ _ => c) = scale p e • den p e (fun _ _ => c) := by
  funext x y
  have hp' : 0 < p := by linarith
  have h1 : 0 < 1-e/p := sub_pos.mpr ((div_lt_one hp').mpr (by linarith [abs_le.mp he]))
  simp only [num, den, du, dv, dw, Pi.smul_apply, smul_eq_mul, scale]
  rw [div_mul_eq_mul_div₀ _ _ (1-e/p), eq_div_iff h1.ne']
  ring

end QuadraticTwists.MixedSeries
