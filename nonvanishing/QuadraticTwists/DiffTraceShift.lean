import QuadraticTwists.DiffTraceKernel
import QuadraticTwists.DiffTraceJet

/-! §21.1. Moving the V-integral. We take the ordinary vertical
residue theorem with polynomial numerator as the external input.
The truncated-exponential specialization is proved here. -/
noncomputable section
namespace QuadraticTwists.DiffTrace
open Arithmetic Arithmetic.MellinBounds Arithmetic.SmoothMellin Finset MeasureTheory Set

def evenKernel (j : ℕ) (p : ℕ → ℂ) (s : ℂ) :=
  (∑ h ∈ range (j/2+1), p h * s^(2*h)) / s^j

def gaussianLine (j : ℕ) (p : ℕ → ℂ) (a : ℝ) (F : ℂ → ℂ) :=
  ∫ t : ℝ, evenKernel j p (line a t) * (Functional.g (line a t) * F (line a t))

def gaussianCoeff (p : ℕ → ℂ) (n : ℕ) :=
  ∑ h ∈ range (n+1), p h * (ec 1 (n-h):ℂ)

/-- Standard contour residue theorem for e^(s²) P(s²) F(s)/s^(j+1),
deg P ≤ j/2. The right side is its ordinary Taylor coefficient at order j.
There is no uniformity requirement on F. -/
def GaussianShift : Prop :=
  ∀ (a : ℝ) (F : ℂ → ℂ) (j : ℕ) (p : ℕ → ℂ), a ≠ 0 →
    (∀ z : ℂ, z.re ∈ uIcc 2 a → DifferentiableAt ℂ F z) →
    (∃ B : ℝ, ∀ z : ℂ, z.re ∈ uIcc 2 a → ‖F z‖ ≤ B) →
    gaussianLine j p 2 F - gaussianLine j p a F =
      if a < 0 then ∑ n ∈ range (j/2+1), gaussianCoeff p n *
        (iteratedDeriv (j-2*n) F 0 / ((j-2*n).factorial:ℂ))
      else 0

def numerator (T : ℝ) (j h : ℕ) :=
  (j.factorial:ℂ)/(T:ℂ)^j * (ec (-1) h:ℂ)

theorem numerator_coeff (T : ℝ) (j n : ℕ) :
    gaussianCoeff (numerator T j) n = (j.factorial:ℂ)/(T:ℂ)^j *
      (if n = 0 then 1 else 0) := by
  have h : ∑ h ∈ range (n+1), ec (-1) h * ec 1 (n-h) = if n=0 then 1 else 0 := by
    rw [← ec_add]
    by_cases hn : n = 0
    · simp [ec,hn]
    simp [ec,hn,zero_pow hn]
  unfold gaussianCoeff numerator
  simp only [mul_assoc,← Finset.mul_sum,← Complex.ofReal_mul,← Complex.ofReal_sum,h]
  split <;> simp

theorem even_eq (T : ℝ) (j : ℕ) {s : ℂ} (hs : s ≠ 0) :
    evenKernel j (numerator T j) s = modifier T j s := by
  rw [evenKernel,Finset.sum_div,modifier,mul_sum]
  refine sum_congr rfl fun h hh => ?_
  have h' := mem_range.mp hh
  have e : s^j = s^(2*h)*s^(j-2*h) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
  unfold numerator ec
  push_cast
  rw [e]
  simp only [div_eq_mul_inv,mul_inv_rev]
  have he : s^(2*h)*(s^(2*h))⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hs)
  linear_combination ((j.factorial:ℂ)*((T:ℂ)^j)⁻¹*(-1)^h*(h.factorial:ℂ)⁻¹*(s^(j-2*h))⁻¹)*he

theorem shifted (hs : GaussianShift) (T : ℝ) (j : ℕ) {a : ℝ} (ha : a ≠ 0)
    (F : ℂ → ℂ) (hd : ∀ z : ℂ, z.re ∈ uIcc 2 a → DifferentiableAt ℂ F z)
    (hb : ∃ B : ℝ, ∀ z : ℂ, z.re ∈ uIcc 2 a → ‖F z‖ ≤ B) :
    gaussianLine j (numerator T j) 2 F - gaussianLine j (numerator T j) a F =
      if a < 0 then iteratedDeriv j F 0 / (T:ℂ)^j else 0 := by
  rw [hs a F j _ ha hd hb]
  split
  · simp only [numerator_coeff]
    rw [sum_eq_single_of_mem 0 (by simp)]
    · simp only [if_true,mul_one,mul_zero,Nat.sub_zero]
      have h : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
      have hcancel (x y z : ℂ) (hx : x ≠ 0) : x/y * (z/x) = z/y := by
        rw [div_mul_div_comm,mul_comm x z,mul_div_mul_right _ _ hx]
      exact hcancel _ _ _ h
    · intro n _ hn
      simp [hn]
  · rfl

variable (I : Instance) {a : ℝ}

theorem line_aux (T : ℝ) (j : ℕ) (ha : a ≠ 0) (x : ℝ) :
    vertical I T j a 0 (Real.log x) = gaussianLine j (numerator T j) a (aux I x) := by
  unfold vertical gaussianLine
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [even_eq T j (line_ne ha t)]
  simp only [twisted,scaled,raw,aux,pow_zero,one_mul,mul_assoc]

def B (T : ℝ) (j : ℕ) (x : ℝ) :=
  (iteratedDeriv j (aux I x) 0 / (T:ℂ)^j).re

theorem move_line (hs : GaussianShift) (T : ℝ) (j : ℕ) (ha : a ≠ 0) (hp : 0 < ell I+a) :
    (fun x => weighted I T j 2 x - (if a < 0 then B I T j x else 0)) = weighted I T j a := by
  have hl : ∀ b ∈ uIcc 2 a, 0 < ell I + b := by
    intro b hb
    have he := hb.1
    rcases min_choice (2:ℝ) a with h|h
    · rw [h] at he; linarith [ell_pos I]
    · rw [h] at he; linarith
  funext x
  have hc : ContinuousOn (fun b => MellinBounds.envelope I 1 b * Real.exp (-b*Real.log x))
      (uIcc 2 a) := by
    intro b hb
    exact ((envelope_cont I (by decide : 0 < 1) (hl _ hb)).mul
      (show ContinuousAt (fun b => Real.exp (-b*Real.log x)) b by fun_prop)).continuousWithinAt
  obtain ⟨b,_,hu⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc hc
  have he := shifted hs T j ha (aux I x) (fun z hz => aux_diff I x z (hl _ hz))
    ⟨_,fun z hz => (aux_bound I x z (hl _ hz)).trans (hu hz)⟩
  rw [← line_aux I T j (by norm_num : (2:ℝ) ≠ 0),← line_aux I T j ha] at he
  have h' := congrArg Complex.re he
  unfold weighted B
  split_ifs at h' ⊢ <;> simp only [Complex.sub_re,Complex.zero_re] at h' <;> linarith only [h']

open Sieve
theorem V_high (hs : GaussianShift) {T : ℝ} (ht : 1 ≤ T) (j d : ℕ) {m : ℕ}
    (mp : 0 < (m:ℝ)) (hm : (m:ℝ) ≤ ell I) {x : ℝ} (hx : 0 < x) :
    |E^[d] (weighted I T j 2) x| ≤ cap j * (upperAt d m * (K I * I.D.q / x)^m) := by
  have h := move_line I hs T j mp.ne' (add_pos (ell_pos I) mp)
  simp only [if_neg (not_lt_of_ge mp.le),sub_zero] at h
  change weighted I T j 2 = weighted I T j m at h
  rw [h]
  exact high_line I ht j d mp hm hx

theorem V_low (hs : GaussianShift) {T : ℝ} (ht : 1 ≤ T) (j d : ℕ) {m : ℕ}
    (mp : 0 < (m:ℝ)) (hm : 2*(m:ℝ) ≤ ell I) {x : ℝ} (hx : 0 < x) :
    |E^[d] (fun y => weighted I T j 2 y - B I T j y) x| ≤
      cap j * (lowerAt d m * (x/(K I * I.D.q))^m) := by
  have hp : 0 < ell I + -(m:ℝ) := by linarith
  have h := move_line I hs T j (neg_ne_zero.mpr mp.ne') hp
  simp only [if_pos (neg_neg_of_pos mp)] at h
  rw [h]
  exact low_line I ht j d mp hm hx

end QuadraticTwists.DiffTrace
