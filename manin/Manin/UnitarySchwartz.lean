import Manin.UnitaryGaussian
import Mathlib.Analysis.Distribution.SchwartzSpace
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! A18. Real Schwartz estimates for the additive archimedean tests.
The first derivative of a Gaussian is its product with a linear form
valued in the dual. Leibniz bounds then give decay in every order. -/

namespace Manin

open scoped ContDiff ComplexConjugate Real

private theorem unitary_exp_bound {b : ℝ} (hb : 0 < b) (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (1 + r) ^ k * Real.exp (-b * r ^ 2) ≤ Real.exp ((k : ℝ) ^ 2 / (4 * b)) := by
  have h : 1 + r ≤ Real.exp r := by rw [add_comm]; exact Real.add_one_le_exp r
  calc
    _ ≤ (Real.exp r) ^ k * Real.exp (-b * r ^ 2) := by gcongr
    _ = Real.exp (k * r + -b * r ^ 2) := by rw [Real.exp_add, Real.exp_nat_mul]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [le_div_iff₀ (by positivity : 0 < 4 * b)]
      nlinarith [sq_nonneg ((k : ℝ) - 2 * b * r)]

/-- A derivative of the form f(x) times a continuous linear map of x
preserves rapid decay inductively in the derivative order. -/
private theorem unitary_gaussian_decay {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (L : E →L[ℝ] E →L[ℝ] ℝ)
    (hd : fderiv ℝ f = fun x => f x • L x)
    (h0 : ∀ k : ℕ, ∃ C : ℝ, ∀ x, (1 + ‖x‖) ^ k * ‖f x‖ ≤ C) (n k : ℕ) :
    ∃ C : ℝ, ∀ x, (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤ C := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    cases n with
    | zero => simpa only [norm_iteratedFDeriv_zero] using h0 k
    | succ n =>
      obtain ⟨l, A, hA, ha⟩ := L.hasTemperateGrowth.norm_iteratedFDeriv_le_uniform_aux n
      choose! C hC using fun i (hi : i ≤ n) => ih i (Nat.lt_succ_of_le hi) (k + l)
      refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A * C i, fun x => ?_⟩
      rw [← norm_iteratedFDeriv_fderiv, hd]
      have hb := norm_iteratedFDeriv_smul_le hf L.hasTemperateGrowth.1 x
        (n := n) (mod_cast le_top)
      refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (1 + ‖x‖) ^ k)).trans ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      calc
        _ ≤ (1 + ‖x‖) ^ k * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
            (A * (1 + ‖x‖) ^ l)) := by
          gcongr
          exact ha _ (Nat.sub_le n i) x
        _ = (n.choose i : ℝ) * A * ((1 + ‖x‖) ^ (k + l) *
            ‖iteratedFDeriv ℝ i f x‖) := by rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hC i (Finset.mem_range_succ_iff.mp hi) x)
          (by positivity)

theorem unitary_gaussian_schwartz {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b : ℝ} (hb : 0 < b) :
    ∃ f : SchwartzMap E ℂ, ∀ x, f x = (Real.exp (-b * ‖x‖ ^ 2) : ℂ) := by
  let g := fun x : E => Real.exp (-b * ‖x‖ ^ 2)
  have hg : ContDiff ℝ ∞ g := (contDiff_const.mul (contDiff_norm_sq ℝ)).exp
  let L : E →L[ℝ] E →L[ℝ] ℝ := (-b) • (2 • innerSL ℝ)
  have hd : fderiv ℝ g = fun x => g x • L x := by
    funext x
    exact ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-b)).exp.fderiv
  have h0 (k : ℕ) : ∃ C : ℝ, ∀ x, (1 + ‖x‖) ^ k * ‖g x‖ ≤ C := by
    refine ⟨Real.exp ((k : ℝ) ^ 2 / (4 * b)), fun x => ?_⟩
    rw [Real.norm_eq_abs, abs_of_pos (show 0 < g x from Real.exp_pos _)]
    exact unitary_exp_bound hb k (norm_nonneg x)
  have hdec (k n : ℕ) : ∃ C : ℝ, ∀ x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n g x‖ ≤ C := by
    obtain ⟨C, hc⟩ := unitary_gaussian_decay g hg L hd h0 n k
    refine ⟨C, fun x => le_trans ?_ (hc x)⟩
    gcongr
    exact le_add_of_nonneg_left zero_le_one
  let f : SchwartzMap E ℝ := ⟨g, hg, hdec⟩
  refine ⟨SchwartzMap.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ)
    (Function.HasTemperateGrowth.const (1 : ℂ)) f, fun x => ?_⟩
  change g x • (1 : ℂ) = (g x : ℂ)
  rw [Complex.real_smul, mul_one]

/-- Multiplication by any natural power of a real-linear form, including
complex conjugation viewed as a real-linear map. -/
theorem unitary_schwartz_mul_pow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : SchwartzMap E ℂ) (L : E →L[ℝ] ℂ) (n : ℕ) :
    ∃ g : SchwartzMap E ℂ, ∀ x, g x = L x ^ n * f x := by
  induction n with
  | zero => exact ⟨f, fun x => by rw [pow_zero, one_mul]⟩
  | succ n ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ)
      L.hasTemperateGrowth g, fun x => ?_⟩
    change g x * L x = _
    rw [hg, pow_succ, mul_right_comm]

theorem unitary_real_schwartz (δ : Bool) :
    ∃ f : SchwartzMap ℝ ℂ, ∀ x, f x = unitaryRealGaussian δ x := by
  obtain ⟨f, hf⟩ := unitary_gaussian_schwartz (E := ℝ) Real.pi_pos
  obtain ⟨g, hg⟩ := unitary_schwartz_mul_pow f Complex.ofRealCLM δ.toNat
  refine ⟨g, fun x => ?_⟩
  rw [hg, hf, Real.norm_eq_abs, sq_abs]
  rfl

theorem unitary_complex_schwartz (m : ℤ) :
    ∃ f : SchwartzMap ℂ ℂ, ∀ z, f z = unitaryComplexGaussian m z := by
  obtain ⟨f, hf⟩ := unitary_gaussian_schwartz (E := ℂ) (mul_pos zero_lt_two Real.pi_pos)
  obtain ⟨g, hg⟩ := unitary_schwartz_mul_pow f (ContinuousLinearMap.id ℝ ℂ) (-m).toNat
  obtain ⟨h, hh⟩ := unitary_schwartz_mul_pow g Complex.conjCLE.toContinuousLinearMap m.toNat
  refine ⟨h, fun z => ?_⟩
  rw [hh, hg, hf, ← mul_assoc, unitaryComplexGaussian, neg_mul (2 : ℝ) π]
  rfl

end Manin
