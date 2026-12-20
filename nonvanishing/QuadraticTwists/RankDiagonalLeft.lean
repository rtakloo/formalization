import QuadraticTwists.RankScaledTower
import QuadraticTwists.RankNumeratorStrip

/-!
# The shifted line of the §21.1 diagonal

After the contour move the diagonal of the differentiated trace is the
residue plus the integral on a line of negative real part.  Here that
integral is bounded by a power of the quotient of the divisor by the
weight, as §5 bounds the undifferentiated diagonal: the modifier is
bounded on the line, the archimedean factor contributes the negative
power of the weight through its envelope, the divisor contributes the
positive power, and the Laurent tower contributes a fixed power of the
conductor, which the envelope cancels.  The constant depends only on the
order of the derivative, the order of the tower and the chosen shift.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankDiagonalLeft
open Complex Set Real MeasureTheory
open QuadraticTwists.Arithmetic.RankScaledTower
open QuadraticTwists.Arithmetic.RankLiftBound
open QuadraticTwists.Arithmetic.RankStripGrowth
open Arithmetic.RankDiagonalKernel Arithmetic.RankDiagonalLine
open Arithmetic.DiagonalMellin MellinBounds Functional Sieve
open Arithmetic.Joint.LogTilt.RankProfile

/-- The divisor of the diagonal is the divisor of the archimedean
factor. -/
theorem factor_divisor (J : Instance) {u : ℕ} (hu : 0 < u) (z : ℂ) :
    MellinBounds.factor J 1 z * Complex.exp (-z * ((Real.log (u:ℝ)):ℂ))
      = MellinBounds.factor J u z := by
  have hu' : (0:ℝ) < u := by exact_mod_cast hu
  have huc : ((u:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hu.ne'
  have hpow : ((u:ℕ):ℂ)^z = Complex.exp (((Real.log (u:ℝ)):ℂ) * z) := by
    rw [show ((u:ℕ):ℂ) = ((u:ℝ):ℂ) by push_cast; rfl,
      Complex.cpow_def_of_ne_zero (by exact_mod_cast huc),Complex.ofReal_log hu'.le]
  rw [MellinBounds.factor,MellinBounds.factor,Nat.cast_one,Complex.one_cpow,div_one,hpow,
    show (-z * ((Real.log (u:ℝ)):ℂ)) = -(((Real.log (u:ℝ)):ℂ) * z) by ring,
    Complex.exp_neg,← div_eq_mul_inv]

/-- **The numerator of the diagonal is the archimedean factor against the
tower in the variable of the manuscript.** -/
theorem numerator_tower (J : Instance) (b : ℕ) {u : ℕ} (hu : 0 < u) (z : ℂ) :
    dnumerator J b u z = MellinBounds.factor J u z *
      ((T J:ℂ) * DiffTrace.lift (tower J.D.q (T J)) b z) := by
  have hscale : DiffTrace.lift (DiffTrace.stripped J.D.q (T J)) b ((T J:ℂ)*z)
      = DiffTrace.lift (fun w => DiffTrace.stripped J.D.q (T J) ((T J:ℂ)*w)) b z :=
    (lift_scale (DiffTrace.stripped_diff _ _) _ b z).symm
  have htow : tower J.D.q (T J) = fun w => Exceptions.PairEuler.cQ J.D.q.primeFactors *
      DiffTrace.stripped J.D.q (T J) ((T J:ℂ)*w) := rfl
  have hconst : DiffTrace.lift (tower J.D.q (T J)) b z
      = Exceptions.PairEuler.cQ J.D.q.primeFactors *
        DiffTrace.lift (fun w => DiffTrace.stripped J.D.q (T J) ((T J:ℂ)*w)) b z := by
    rw [htow,lift_const_mul]
  rw [dnumerator,factor_divisor J hu z,hscale,hconst]
  ring

/-- The modifier of the shifted kernel is bounded on the line. -/
theorem kernel_cap (J : Instance) (hT : 1 ≤ T J) (j b : ℕ) {m : ℕ} (hm : 0 < m) (t : ℝ) :
    ‖DiffTrace.evenKernel (j+b+1) (truncated (T J) j b) (line (-(m:ℝ)) t)‖
      ≤ DiffTrace.cap j := by
  have hm' : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hT0 : (0:ℝ) < T J := by linarith
  have ha : (-(m:ℝ)) ≠ 0 := by intro h; linarith [neg_eq_zero.mp h]
  have hs : line (-(m:ℝ)) t ≠ 0 := MellinBounds.line_ne ha t
  have habs : (1:ℝ) ≤ ‖line (-(m:ℝ)) t‖ := by
    have h := Complex.abs_re_le_norm (line (-(m:ℝ)) t)
    rw [line_re,abs_neg,abs_of_nonneg (by linarith : (0:ℝ) ≤ (m:ℝ))] at h
    linarith
  have hone : 1/T J ≤ ‖line (-(m:ℝ)) t‖ :=
    le_trans ((div_le_one hT0).mpr hT) habs
  have hmod := DiffTrace.modifier_bound hT j hone
  have hden : (1:ℝ) ≤ ‖((T J:ℂ)*line (-(m:ℝ)) t)^(b+1)‖ := by
    rw [norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT0]
    exact one_le_pow₀ (by nlinarith)
  rw [even_shifted (T J) hT0.ne' j b hs,norm_div]
  exact le_trans (div_le_self (norm_nonneg _) hden) hmod

/-- The integrand on the shifted line, against the Gaussian majorant. -/
theorem left_integrand (J : Instance) (hT : 1 ≤ T J) {u m : ℕ} (hu : 0 < u) (hm : 0 < m)
    (hK : 4*(m:ℝ) ≤ K J) (j b : ℕ) {C : ℝ} (hC : 0 ≤ C) {D : ℕ}
    (hb : boundOn (-(m:ℝ)) (-(m:ℝ)) C D (DiffTrace.lift (tower J.D.q (T J)) b)) (t : ℝ) :
    ‖DiffTrace.evenKernel (j+b+1) (truncated (T J) j b) (line (-(m:ℝ)) t) *
      (g (line (-(m:ℝ)) t) * dnumerator J b u (line (-(m:ℝ)) t))‖
      ≤ (DiffTrace.cap j * C * T J *
          (cost (-(m:ℝ)) * MellinBounds.envelope J u (-(m:ℝ)))) * fee m D t := by
  have hm' : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hT0 : (0:ℝ) < T J := by linarith
  have ha : (-(m:ℝ)) < 0 := by linarith
  have hell : 0 < ell J + -(m:ℝ) := by
    rw [twice_ell] at hK; linarith
  have hmem : (line (-(m:ℝ)) t).re ∈ Icc (-(m:ℝ)) (-(m:ℝ)) := by
    rw [line_re]; exact ⟨le_rfl,le_rfl⟩
  have htower := hb _ hmem
  have hprod := product_bound J hu ha.ne hell t
  have hpoly := polynomial_bound J hu ha.ne hell D t
  rw [norm_mul,norm_pow,norm_neg] at hpoly
  have hsum : ‖g (line (-(m:ℝ)) t) * MellinBounds.factor J u (line (-(m:ℝ)) t)‖ *
      (1+‖line (-(m:ℝ)) t‖^D) ≤
      (cost (-(m:ℝ)) * MellinBounds.envelope J u (-(m:ℝ))) * fee m D t := by
    rw [fee,mul_add,mul_add,mul_one,mul_comm _ (‖line (-(m:ℝ)) t‖^D)]
    exact add_le_add hprod hpoly
  have hcap := DiffTrace.cap_nonneg j
  have hsplit : ‖g (line (-(m:ℝ)) t) * dnumerator J b u (line (-(m:ℝ)) t)‖
      = ‖g (line (-(m:ℝ)) t) * MellinBounds.factor J u (line (-(m:ℝ)) t)‖ *
        (T J * ‖DiffTrace.lift (tower J.D.q (T J)) b (line (-(m:ℝ)) t)‖) := by
    rw [numerator_tower J b hu]
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT0]
    ring
  rw [norm_mul,hsplit]
  calc ‖DiffTrace.evenKernel (j+b+1) (truncated (T J) j b) (line (-(m:ℝ)) t)‖ *
        (‖g (line (-(m:ℝ)) t) * MellinBounds.factor J u (line (-(m:ℝ)) t)‖ *
          (T J * ‖DiffTrace.lift (tower J.D.q (T J)) b (line (-(m:ℝ)) t)‖))
      ≤ DiffTrace.cap j *
        (‖g (line (-(m:ℝ)) t) * MellinBounds.factor J u (line (-(m:ℝ)) t)‖ *
          (T J * (C*(1+‖line (-(m:ℝ)) t‖^D)))) := by
        refine mul_le_mul (kernel_cap J hT j b hm t) ?_
          (mul_nonneg (norm_nonneg _) (mul_nonneg hT0.le (norm_nonneg _))) hcap
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left htower hT0.le
    _ = (DiffTrace.cap j * C * T J) *
        (‖g (line (-(m:ℝ)) t) * MellinBounds.factor J u (line (-(m:ℝ)) t)‖ *
          (1+‖line (-(m:ℝ)) t‖^D)) := by ring
    _ ≤ (DiffTrace.cap j * C * T J) *
        ((cost (-(m:ℝ)) * MellinBounds.envelope J u (-(m:ℝ))) * fee m D t) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg (mul_nonneg hcap hC) hT0.le)
    _ = _ := by ring

/-- The integral on the shifted line, with the constant of the line. -/
theorem left_line (J : Instance) (hT : 1 ≤ T J) {u m : ℕ} (hu : 0 < u) (hm : 0 < m)
    (hK : 4*(m:ℝ) ≤ K J) (j b : ℕ) {C : ℝ} (hC : 0 ≤ C) {D : ℕ}
    (hb : boundOn (-(m:ℝ)) (-(m:ℝ)) C D (DiffTrace.lift (tower J.D.q (T J)) b)) :
    ‖DiffTrace.gaussianLine (j+b+1) (truncated (T J) j b) (-(m:ℝ)) (dnumerator J b u)‖
      ≤ (DiffTrace.cap j * C * T J *
          (cost (-(m:ℝ)) * MellinBounds.envelope J u (-(m:ℝ)))) * ∫ t : ℝ, fee m D t := by
  have h := norm_integral_le_of_norm_le ((fee_integrable m D).const_mul _)
    (Filter.Eventually.of_forall (left_integrand J hT hu hm hK j b hC hb))
  rw [integral_const_mul] at h
  exact h

/-- **The shifted line of the diagonal is small.** The constant depends
on the order of the derivative, the order of the tower and the shift;
the conductor appears only through the fixed power left by the Laurent
tower, and the tilt only through its single factor. -/
theorem diagonal_left (H : RankZetaGrowth.ZetaGrowth) (j b m : ℕ) (hm : 0 < m) (hbm : b < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : Instance) (u : ℕ), 0 < u → 1 ≤ T J → 4*(m:ℝ) ≤ K J →
      ‖DiffTrace.gaussianLine (j+b+1) (truncated (T J) j b) (-(m:ℝ)) (dnumerator J b u)‖
        ≤ C * T J * (J.D.q:ℝ)^b * ((u:ℝ)/K J)^m := by
  have hm' : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hbm' : (b:ℝ) < (m:ℝ) := by exact_mod_cast hbm
  obtain ⟨C,D,hC,hbound⟩ := lift_tower_bound H b (M := m+b) (s := -(m:ℝ)) (t := -(m:ℝ))
    (by omega) (by linarith) (by linarith) (by push_cast; linarith)
  have hfee : (0:ℝ) ≤ ∫ t : ℝ, fee m D t := by
    apply integral_nonneg
    intro t
    unfold fee polynomialMajorant damping
    positivity
  have hcost : (0:ℝ) ≤ cost (-(m:ℝ)) := by unfold cost; positivity
  have hcap := DiffTrace.cap_nonneg j
  have hpi : (0:ℝ) ≤ (8*π)^m := by positivity
  refine ⟨DiffTrace.cap j * C * cost (-(m:ℝ)) * (8*π)^m * (∫ t : ℝ, fee m D t),
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hcap hC) hcost) hpi) hfee,
    fun J u hu hT hK => ?_⟩
  have hq : (0:ℝ) < (J.D.q:ℝ) := by exact_mod_cast J.D.positive
  have hk : (0:ℝ) < K J := zero_lt_one.trans (weight_gt J)
  have hT0 : (0:ℝ) < T J := by linarith
  have hell : 2*(m:ℝ) ≤ ell J := by rw [twice_ell] at hK; linarith
  have henv := negative_envelope J hu hell
  have hq' : (0:ℝ) ≤ (J.D.q:ℝ)^(m+b) := by positivity
  have hA : (0:ℝ) ≤ DiffTrace.cap j * (C*(J.D.q:ℝ)^(m+b)) * T J :=
    mul_nonneg (mul_nonneg hcap (mul_nonneg hC hq')) hT0.le
  have hd : (J.D.q:ℝ)^(m+b) * ((u:ℝ)/(K J * J.D.q))^m
      = (J.D.q:ℝ)^b * ((u:ℝ)/K J)^m := by
    rw [pow_add,div_pow,div_pow,mul_pow]
    field_simp
    ring
  calc ‖DiffTrace.gaussianLine (j+b+1) (truncated (T J) j b) (-(m:ℝ)) (dnumerator J b u)‖
      ≤ (DiffTrace.cap j * (C*(J.D.q:ℝ)^(m+b)) * T J *
          (cost (-(m:ℝ)) * MellinBounds.envelope J u (-(m:ℝ)))) * ∫ t : ℝ, fee m D t :=
        left_line J hT hu hm hK j b (mul_nonneg hC hq')
          (hbound J.D.q J.D.positive (T J) hT0.ne')
    _ ≤ (DiffTrace.cap j * (C*(J.D.q:ℝ)^(m+b)) * T J *
          (cost (-(m:ℝ)) * ((8*π)^m * ((u:ℝ)/(K J * J.D.q))^m))) * ∫ t : ℝ, fee m D t := by
        apply mul_le_mul_of_nonneg_right _ hfee
        apply mul_le_mul_of_nonneg_left _ hA
        exact mul_le_mul_of_nonneg_left henv hcost
    _ = (DiffTrace.cap j * C * cost (-(m:ℝ)) * (8*π)^m * (∫ t : ℝ, fee m D t)) * T J *
          ((J.D.q:ℝ)^(m+b) * ((u:ℝ)/(K J * J.D.q))^m) := by ring
    _ = _ := by rw [hd]; ring

end QuadraticTwists.Arithmetic.RankDiagonalLeft
