import QuadraticTwists.LogLower

/-! # The one-prime law for the negative tilt in §17.1 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Sieve Transfer MeasureTheory Finset Real

abbrev Axis := Set.Icc (-2:ℝ) 2

def localWeight (p : ℕ) (a : ℝ) (x : Axis) :=
  (1 + a / (1+a^2) * x.val) * densityAt p x.val

theorem local_continuous {p : ℕ} (hp : p.Prime) (a : ℝ) :
    Continuous (localWeight p a) :=
  (continuous_const.add (continuous_const.mul continuous_subtype_val)).mul
    (densityAt_continuous hp)

theorem local_nonneg {p : ℕ} (hp : p.Prime) (a : ℝ) (x : Axis) :
    0 ≤ localWeight p a x := by
  refine mul_nonneg ?_ (densityAt_pos hp x).le
  rw [div_mul_eq_mul_div,← neg_le_iff_add_nonneg',le_div_iff₀ (by positivity)]
  have ht := abs_le.mpr x.property
  nlinarith [sq_nonneg (a + x.val/2),pow_le_pow_left₀ (abs_nonneg _) ht 2,sq_abs x.val]

theorem even_average {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : a^2 = 1/(p:ℝ)) (k : ℕ) :
    (∫ x, Typical.U k x.val * densityAt p x.val ∂satoTate) =
      if Even k then a^k else 0 := by
  rw [satoTate_density hp]
  split
  · rename_i he
    obtain ⟨j,rfl⟩ := he
    rw [← two_mul,pow_mul,pow_mul,ha,Real.sq_sqrt (by positivity),div_pow,one_pow]
  · rfl

theorem local_average {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : a^2 = 1/(p:ℝ)) (k : ℕ) :
    (∫ x, Typical.U k x.val * localWeight p a x ∂satoTate) = a^k := by
  letI := satoTate_probability
  let f := fun (j : ℕ) (x : Axis) => Typical.U j x.val * densityAt p x.val
  have hi (j : ℕ) : Integrable (f j) satoTate :=
    ((U_continuous j).mul (densityAt_continuous hp)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hv (j : ℕ) : (∫ x, f j x ∂satoTate) = if Even j then a^j else 0 :=
    even_average hp ha j
  cases k with
  | zero =>
    have e (x : Axis) : Typical.U 0 x.val * localWeight p a x =
        f 0 x + (a/(1+a^2)) * f 1 x := by simp only [localWeight,f,Typical.U]; ring
    simp_rw [e]
    rw [integral_add (hi 0) ((hi 1).const_mul _),integral_const_mul,hv,hv]
    simp
  | succ k =>
    have e (x : Axis) : Typical.U (k+1) x.val * localWeight p a x =
        f (k+1) x + (a/(1+a^2)) * (f (k+2) x + f k x) := by
      simp only [localWeight,f,cheb_rec]; ring
    simp_rw [e]
    have hi' : Integrable (fun x => f (k+2) x + f k x) satoTate := (hi _).add (hi _)
    rw [integral_add (hi _) (hi'.const_mul _),integral_const_mul,
      integral_add (hi _) (hi _),hv,hv,hv]
    by_cases h : Even k
    · simp only [Nat.even_add_one,Nat.even_add,even_two,h,not_true_eq_false,if_false,if_true,
        iff_true,zero_add,not_false_eq_true]
      have hd : 0 < 1+a^2 := by positivity
      rw [div_mul_eq_mul_div,div_eq_iff hd.ne',pow_succ a (k+1),pow_succ a k]
      ring
    · simp [Nat.even_add,h]

end QuadraticTwists.Arithmetic.Joint.LogTilt
