import HilbertOscillation
import HilbertPoisson

/-! §27. Convert L¹ bounds on the scaled amplitudes and their derivatives
to the two Fourier bounds, keeping arbitrary side lengths. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Oscillation
open Finset MeasureTheory
variable {V α : Type*} [Fintype V]

structure Axis (L C : ℝ) (b : ℕ) where
  phase : ℝ → ℝ
  cutoff : ℝ → ℂ
  derivPhase : ℝ → ℝ
  quotient : ℝ → ℂ
  dq : ℝ → ℂ
  F : ℕ → ℝ → ℂ
  start : F 0 = fun x => wave phase x * cutoff x
  hp : ∀ x, HasDerivAt phase (derivPhase x) x
  hg : ∀ x, HasDerivAt quotient (dq x) x
  hf : Integrable cutoff
  h₀ : Integrable quotient
  h₁ : Integrable dq
  cancel : 1 < L → ∀ x, (derivPhase x : ℂ) * quotient x = cutoff x
  basic : (∫ x, ‖cutoff x‖) ≤ C
  gain : 1 < L → (∫ x, ‖dq x‖) ≤ C/L
  integrable : ∀ j ≤ b, Integrable (F j)
  derivatives : ∀ j < b, ∀ x, HasDerivAt (F j) (F (j+1) x) x
  last : (∫ x, ‖F b x‖) ≤ C*L^b

variable {L C : V → ℝ} {b : ℕ}
def coeff {l c : ℝ} (a : Axis l c b) (q : ℝ) := osc (fun x => q*x) (a.F 0)

theorem coeff_basic {l c : ℝ} (a : Axis l c b) (q : ℝ) : ‖coeff a q‖ ≤ c := by
  apply (trivial_bound _ _).trans
  simp only [a.start,norm_mul,wave_norm,one_mul]
  exact a.basic

theorem coeff_zero {l c : ℝ} (a : Axis l c b) (hl : 1 ≤ l) : ‖coeff a 0‖ ≤ c/l := by
  have e : coeff a 0 = osc a.phase a.cutoff := by
    unfold coeff osc
    rw [a.start]
    simp [wave]
  rcases hl.eq_or_lt with h | h
  · have he : c/l = c := by rw [← h,div_one]
    exact (coeff_basic a 0).trans_eq he.symm
  rw [e]
  have hz := zero_mode a.hp a.hg a.hf a.h₀ a.h₁ (a.cancel h) a.basic a.gain
  rw [max_eq_right hl] at hz
  exact hz

theorem product_decay (a : ∀ j, Axis (L j) (C j) b) (hc : ∀ j, 0 ≤ C j)
    (q : V → ℝ) (j : V) :
    ‖∏ i, coeff (a i) (q i)‖ * |q j|^b ≤ (∏ i, C i) * L j^b := by
  classical
  rw [norm_prod, ← prod_erase_mul _ _ (mem_univ j),
    ← prod_erase_mul _ C (mem_univ j), mul_assoc, mul_assoc]
  apply mul_le_mul (prod_le_prod (fun _ _ => norm_nonneg _)
    (fun i _ => coeff_basic (a i) (q i))) _ (by positivity) (prod_nonneg fun i _ => hc i)
  exact (repeat_parts (q j) (a j).F b (a j).integrable (a j).derivatives).trans (a j).last

/-- The frequencies X are in radians. The nonnegative scale R includes
the Jacobian and covolume of the chosen lattice measure. -/
theorem tensor_poisson [DecidableEq V] (v : V) (a : ∀ j, Axis (L j) (C j) b)
    (W : V → ℝ) (X : α → V → ℝ) (total : ℂ) {R D c : ℝ}
    (hr : 0 ≤ R) (hd : 0 < D) (hc : 0 < c) (hC : ∀ j, 0 ≤ C j)
    (hw : ∀ j, 0 < W j) (hl : ∀ j, 1 ≤ L j) (hb : Fintype.card V+1 ≤ b)
    (cap : D^Fintype.card V * (∏ j, L j) < c * ∏ j, W j)
    (sep : ∀ x y, x ≠ y → c ≤ ∏ j, |X x j-X y j|)
    (hn : ∀ x, c ≤ ∏ j, |X x j|)
    (eq : total = (R:ℂ) * (∏ j, coeff (a j) 0) +
      ∑' x, (R:ℂ) * ∏ j, coeff (a j) (X x j * W j)) :
    ‖total‖ ≤ R*(∏ j, C j)/(∏ j, L j) +
      2 * ((4:ℝ)^Fintype.card V+1) * (R*(∏ j, C j)/D^b) := by
  have hA := mul_nonneg hr (prod_nonneg (s := univ) (f := C) fun i _ => hC i)
  refine (Boxes.poisson_bound v W L X _ total _ hd hA hc hw
    (fun i => lt_of_lt_of_le zero_lt_one (hl i)) hb cap sep hn ?_ ?_ eq).2
  · intro x j
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,mul_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hr
    simpa only [abs_mul, abs_of_pos (hw j)] using product_decay a hC (fun i => X x i * W i) j
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,
      norm_prod,mul_div_assoc,← prod_div_distrib]
    exact mul_le_mul_of_nonneg_left (prod_le_prod (fun _ _ => norm_nonneg _)
      (fun i _ => coeff_zero (a i) (hl i))) hr

end QuadraticTwists.Hilbert.Oscillation
