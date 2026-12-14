import QuadraticTwists.PlaneBound
import QuadraticTwists.WindowJets
import QuadraticTwists.LargeDelta
import QuadraticTwists.PlaneParts

/-! # A determinant identity for integration by parts on the log plane
The same two vector fields work on the whole fixed support. Their linear
combination removes a possible zero of either coordinate derivative. -/
noncomputable section
namespace QuadraticTwists.Frequency.Plane
open Real MeasureTheory Set
variable {W : Test} {D : ℕ → ℕ → ℝ}

theorem identity (C A B t a b : ℝ) (p : ℝ × ℝ) :
    ((C*sin t)^2-4*A*B) * factor a b p =
    4*B * (factor (a-1) b p * terms C A B t (1,0) p 1) +
    (2*(C*sin t)) * (factor (a-1/2) (b-1/2) p * terms C A B t (0,1) p 1) := by
  have h₁ : factor (a-1) b p * exp p.1 = factor a b p := by
    unfold factor
    rw [← exp_add]; congr 1; ring
  have h₂ : factor (a-1/2) (b-1/2) p * exp (center p) = factor a b p := by
    unfold factor center
    rw [← exp_add]; congr 1; ring
  have h₃ : factor (a-1) b p * exp (center p) = factor (a-1/2) (b-1/2) p * exp p.2 := by
    unfold factor center
    rw [← exp_add,← exp_add]; congr 1; ring
  simp only [terms,show center (1,0) = 1/2 by norm_num [center],
    show center (0,1) = 1/2 by norm_num [center],pow_one]
  linear_combination 4*A*B*h₁ - (C*sin t)^2*h₂ - 2*B*C*sin t*h₃

def grad (C A B t : ℝ) (d : ℝ × ℝ) (W : Test) : Test :=
  fun p => W p * (terms C A B t d p 1:ℂ)

theorem integrable {W : Test} (hw : Continuous W) (hc : HasCompactSupport W)
    (C A B t ν : ℝ) : Integrable (fun p => W p * Saddle.wave (phase C A B t ν p)) := by
  have h : Continuous (fun p => Saddle.wave (phase C A B t ν p)) := by
    unfold Saddle.wave phase center; fun_prop
  exact (hw.mul h).integrable_of_hasCompactSupport hc.mul_right

theorem grad_int (u : Jets W D) (i j : ℕ) (a b C A B t ν : ℝ) (d : ℝ × ℝ) :
    Integrable (fun p => grad C A B t d (scale a b (u.f i j)) p *
      Saddle.wave (phase C A B t ν p)) := by
  have h : Continuous (fun p => (terms C A B t d p 1 : ℂ)) := by
    unfold terms center; fun_prop
  exact integrable ((scale_cont a b (u.cont i j)).mul h)
    (scale_compact a b (compact u i j)).mul_right _ _ _ _ _

theorem distribute (u : Jets W D) (i j : ℕ) (a b C A B t ν : ℝ) :
    (((C*sin t)^2-4*A*B:ℝ):ℂ) * oscillate (scale a b (u.f i j)) (phase C A B t ν) =
      ((4*B:ℝ):ℂ) * oscillate (grad C A B t (1,0) (scale (a-1) b (u.f i j))) (phase C A B t ν) +
      ((2*(C*sin t):ℝ):ℂ) * oscillate (grad C A B t (0,1)
        (scale (a-1/2) (b-1/2) (u.f i j))) (phase C A B t ν) := by
  unfold oscillate
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul]
  refine Eq.trans ?_ (integral_add ((grad_int u i j (a-1) b C A B t ν (1,0)).const_mul _)
    ((grad_int u i j (a-1/2) (b-1/2) C A B t ν (0,1)).const_mul _))
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  have h := congrArg Complex.ofReal (identity C A B t a b p)
  simp only [Complex.ofReal_mul,Complex.ofReal_add] at h
  simp only [grad,scale,Complex.ofReal_mul]
  linear_combination (u.f i j p * Saddle.wave (phase C A B t ν p))*h

theorem estimate_grad (u : Jets W D) (i j m n : ℕ) (a b C A B t ν : ℝ)
    (d : ℝ × ℝ) (hd : d = (1,0) ∨ d = (0,1))
    (h : ∀ p, HasDerivAt (fun s => u.f i j (slice p d s)) (u.f m n p) 0) :
    ‖oscillate (grad C A B t d (scale a b (u.f i j))) (phase C A B t ν)‖ ≤
      |a*d.1+b*d.2| * ‖oscillate (scale a b (u.f i j)) (phase C A B t ν)‖ +
      ‖oscillate (scale a b (u.f m n)) (phase C A B t ν)‖ := by
  let r := a*d.1+b*d.2
  have he := congrArg norm (parts (scale_cont a b (u.cont i j)) (scale_compact a b (compact u i j))
    (diff_cont a b r (u.cont i j) (u.cont m n)) (diff_compact a b r (compact u i j) (compact u m n))
    d hd (scale_diff a b d h) C A B t ν)
  rw [norm_mul,norm_neg,Complex.norm_I,one_mul] at he
  unfold grad
  rw [← he]
  have h₁ := integrable (scale_cont a b (u.cont i j)) (scale_compact a b (compact u i j)) C A B t ν
  have h₂ := integrable (scale_cont a b (u.cont m n)) (scale_compact a b (compact u m n)) C A B t ν
  unfold oscillate diff
  simp_rw [add_mul,mul_assoc (r:ℂ)]
  rw [integral_add (h₁.const_mul (r:ℂ)) h₂,integral_const_mul]
  apply (norm_add_le _ _).trans_eq
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]

theorem iterate (D : ℕ → ℕ → ℝ) (n : ℕ) (a b : ℝ) (i j : ℕ) :
    ∃ T : ℝ, 0 < T ∧ ∀ {W : Test} (u : Jets W D) (C A B t ν R : ℝ),
      0 < C → |B| ≤ 8*C → 0 < R → R ≤ (C*sin t)^2 - 4*A*B →
      ‖oscillate (scale a b (u.f i j)) (phase C A B t ν)‖ ≤ T * (C/R)^n := by
  induction n generalizing a b i j with
  | zero =>
    refine ⟨1+|cost a b (D i j)|, by positivity,?_⟩
    intro W u C A B t ν R _ _ _ _
    rw [pow_zero,mul_one]
    exact (basic u a b i j _).trans (by linarith [le_abs_self (cost a b (D i j))])
  | succ n ih =>
    obtain ⟨P,hP,hp⟩ := ih (a-1) b i j
    obtain ⟨Q,hQ,hq⟩ := ih (a-1) b (i+1) j
    obtain ⟨U,hU,hu⟩ := ih (a-1/2) (b-1/2) i j
    obtain ⟨V,hV,hv⟩ := ih (a-1/2) (b-1/2) i (j+1)
    refine ⟨32*(|a-1| * P+Q)+2*(|b-1/2| * U+V),by positivity,?_⟩
    intro W u C A B t ν R hc hb hr hr'
    have ex := estimate_grad u i j (i+1) j (a-1) b C A B t ν (1,0) (Or.inl rfl) (u.dx i j)
    have ey := estimate_grad u i j i (j+1) (a-1/2) (b-1/2) C A B t ν (0,1) (Or.inr rfl) (u.dy i j)
    simp only [mul_one,mul_zero,zero_add,add_zero] at ex ey
    have hx := ex.trans (add_le_add
      (mul_le_mul_of_nonneg_left (hp u C A B t ν R hc hb hr hr') (abs_nonneg _))
      (hq u C A B t ν R hc hb hr hr'))
    have hy := ey.trans (add_le_add
      (mul_le_mul_of_nonneg_left (hu u C A B t ν R hc hb hr hr') (abs_nonneg _))
      (hv u C A B t ν R hc hb hr hr'))
    have h₁ : ‖((4*B:ℝ):ℂ)‖ ≤ 32*C := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_mul]; norm_num; linarith
    have h₂ : ‖((2*(C*sin t):ℝ):ℂ)‖ ≤ 2*C := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos hc,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hc.le (abs_sin_le_one _)) (by norm_num)
    have hz : R ≤ ‖(((C*sin t)^2 - 4*A*B:ℝ):ℂ)‖ := by
      rw [Complex.norm_real,Real.norm_eq_abs]; exact hr'.trans (le_abs_self _)
    apply le_of_mul_le_mul_left _ hr
    refine (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans ?_
    rw [← norm_mul,distribute]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    refine (add_le_add (mul_le_mul h₁ hx (norm_nonneg _) (by positivity))
      (mul_le_mul h₂ hy (norm_nonneg _) (by positivity))).trans_eq ?_
    rw [pow_succ]
    field_simp
    ring

open Arithmetic Arithmetic.Sieve

/-- On the angular region where the determinant is at least K² in
absolute value (here positive), each iteration saves a half power. -/
theorem estimate (H : MellinBounds.Inputs) : PlaneEstimate := by
  intro s _
  obtain ⟨D,hD⟩ := window_jets H
  obtain ⟨n,hn⟩ := exists_nat_gt (2*s)
  obtain ⟨T,hT,h⟩ := iterate D n 0 0 0 0
  refine ⟨T*(4*π)^n,by positivity,?_⟩
  intro J L hk he u hu b C A B t ν hc hc' hb hg
  have hj : 0 < K J := by linarith
  obtain ⟨d⟩ := hD J L hk he u hu b
  have hh := h d C A B t ν (K J^2) hc hb (by positivity) hg
  have h0 : scale 0 0 (d.f 0 0) = window J L u b := by
    rw [d.zero]; funext p; simp [scale,factor]
  rw [h0] at hh
  refine hh.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hT.le
  refine (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right hc' (sq_nonneg (K J))) n).trans ?_
  rw [mul_div_assoc,show K J^2 = K J^(2:ℝ) by norm_cast,← Real.rpow_sub hj,
    mul_pow,← Real.rpow_mul_natCast hj.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (weight_gt J).le (by linarith)) (by positivity)

end QuadraticTwists.Frequency.Plane
