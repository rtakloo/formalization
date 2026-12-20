import QuadraticTwists.RankDiagonalLeft
import QuadraticTwists.DiffTraceDouble

/-!
# The residue of the §21.1 diagonal is the model

The contour move leaves the Taylor sum of the numerator against the
coefficients of the truncated exponential.  Here that sum is identified
with the coefficient that the product action of the manuscript uses: in
the variable `z = Ts` of the model the numerator of the diagonal is the
archimedean factor, the divisor and the Laurent tower, which is exactly
`numeratorD` without its Gaussian head, and the coefficients of the
truncated exponential against the Gaussian are the even coefficients
`wave` of that head.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankResidueModel
open Complex Finset
open Arithmetic.RankDiagonalKernel Arithmetic.RankDiagonalLeft
open Arithmetic.RankScaledTower MellinBounds Sieve
open Arithmetic.Joint.LogTilt.RankProfile

/-- **The archimedean factor is the Mellin factor of the manuscript** in
the variable of the model. -/
theorem arch_factor (J : Instance) (hT : T J ≠ 0) (z : ℂ) :
    DiffTrace.arch (K J) (J.D.q:ℝ) (T J) ((T J:ℂ)*z) = MellinBounds.factor J 1 z := by
  have hTc : (T J:ℂ) ≠ 0 := by exact_mod_cast hT
  have hb : (0:ℝ) < MellinBounds.base J := MellinBounds.base_pos J
  have hbe : ((MellinBounds.base J : ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hhalf : ((K J/2 : ℝ):ℂ) = ((MellinBounds.ell J : ℝ):ℂ) := by
    rw [MellinBounds.twice_ell]
    push_cast
    ring
  rw [DiffTrace.arch,mul_div_cancel_left₀ z hTc,MellinBounds.factor_form,hhalf,
    Complex.cpow_def_of_ne_zero hbe,← Complex.ofReal_log hb.le,MellinBounds.base]
  push_cast
  rw [Complex.one_cpow,div_one]
  ring

/-- The numerator of the diagonal in the variable of the model. -/
def model (J : Instance) (b : ℕ) (v : ℝ) : ℂ → ℂ :=
  (DiffTrace.arch (K J) (J.D.q:ℝ) (T J) * DiffTrace.twistExp v) *
    DiffTrace.lift (DiffTrace.stripped J.D.q (T J)) b

theorem model_analytic (J : Instance) (hK : 2 < K J) (hT : 1 ≤ T J) (b : ℕ) (v : ℝ) :
    AnalyticAt ℂ (model J b v) 0 := by
  have hd : AnalyticAt ℂ (DiffTrace.arch (K J) (J.D.q:ℝ) (T J)) 0 :=
    (DiffTrace.arch_diff hK hT).analyticAt (Metric.ball_mem_nhds _ (by norm_num))
  exact (hd.mul (by unfold DiffTrace.twistExp; fun_prop)).mul
    (DiffTrace.lift_analytic ((DiffTrace.stripped_diff _ _).analyticAt _) b)

/-- **The numerator of the diagonal is the model at the scaled
argument.** -/
theorem dnumerator_model (J : Instance) (hT : T J ≠ 0) (b : ℕ) {u : ℕ} (hu : 0 < u) (z : ℂ) :
    dnumerator J b u z = (T J:ℂ) * Exceptions.PairEuler.cQ J.D.q.primeFactors *
      model J b (Real.log (u:ℝ)/T J) ((T J:ℂ)*z) := by
  have hTc : (T J:ℂ) ≠ 0 := by exact_mod_cast hT
  have hexp : DiffTrace.twistExp (Real.log (u:ℝ)/T J) ((T J:ℂ)*z)
      = Complex.exp (-z * ((Real.log (u:ℝ)):ℂ)) := by
    unfold DiffTrace.twistExp
    congr 1
    push_cast
    field_simp
    ring
  rw [dnumerator,model,Pi.mul_apply,Pi.mul_apply,arch_factor J hT z,hexp]
  ring

theorem coeff_dnumerator (J : Instance) (hK : 2 < K J) (hT : 1 ≤ T J) (b : ℕ) {u : ℕ}
    (hu : 0 < u) (n : ℕ) :
    DiffTrace.coeff (dnumerator J b u) n =
      (T J:ℂ)^n * ((T J:ℂ) * Exceptions.PairEuler.cQ J.D.q.primeFactors) *
        DiffTrace.coeff (model J b (Real.log (u:ℝ)/T J)) n := by
  have hT0 : T J ≠ 0 := by intro h; rw [h] at hT; linarith
  have hm := model_analytic J hK hT b (Real.log (u:ℝ)/T J)
  have hs : AnalyticAt ℂ (fun z => model J b (Real.log (u:ℝ)/T J) ((T J:ℂ)*z)) 0 := by
    have h0 : AnalyticAt ℂ (model J b (Real.log (u:ℝ)/T J)) ((T J:ℂ)*(0:ℂ)) := by
      simpa using hm
    exact h0.comp (by fun_prop : AnalyticAt ℂ (fun z : ℂ => (T J:ℂ)*z) 0)
  have hfun : dnumerator J b u = fun z => ((T J:ℂ) * Exceptions.PairEuler.cQ J.D.q.primeFactors) *
      model J b (Real.log (u:ℝ)/T J) ((T J:ℂ)*z) :=
    funext fun z => dnumerator_model J hT0 b hu z
  rw [DiffTrace.coeff,hfun,iteratedDeriv_const_mul hs.contDiffAt,
    DiffTrace.rescale n _ hm,DiffTrace.coeff]
  field_simp
  ring

/-- **The coefficients of the truncated exponential against the Gaussian
are the even coefficients of the Gaussian head.** -/
theorem gauss_wave {T : ℝ} (hT : T ≠ 0) (j b n : ℕ) :
    DiffTrace.gaussianCoeff (truncated T j b) n =
      ((j.factorial:ℂ)/(T:ℂ)^(j+b+1)) * ((T:ℂ)^(2*n) * (DiffTrace.wave T j (2*n) : ℂ)) := by
  have hTc : (T:ℂ) ≠ 0 := by exact_mod_cast hT
  have hreal : DiffTrace.wave T j (2*n) =
      (∑ k ∈ range (n+1), if 2*k ≤ j then DiffTrace.ec (-1) k * DiffTrace.ec 1 (n-k) else 0) *
        (T⁻¹)^(2*n) := by
    unfold DiffTrace.wave
    split_ifs with hc
    · rw [show 2*n/2 = n from by omega]
    · exact absurd (show 2*(2*n/2) = 2*n from by omega) hc
  have hwave : (DiffTrace.wave T j (2*n) : ℂ) =
      (∑ k ∈ range (n+1), if 2*k ≤ j then ((DiffTrace.ec (-1) k * DiffTrace.ec 1 (n-k) : ℝ):ℂ) else 0) *
        ((T:ℂ)⁻¹)^(2*n) := by
    rw [hreal,Complex.ofReal_mul,Complex.ofReal_sum]
    congr 1
    · exact sum_congr rfl fun k _ => by split <;> simp
    · push_cast
      rfl
  rw [DiffTrace.gaussianCoeff,hwave,Finset.sum_mul,Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun h hh => ?_
  have hle : h ≤ j/2 ↔ 2*h ≤ j := by omega
  rw [truncated]
  by_cases hcase : h ≤ j/2
  · rw [if_pos hcase,if_pos (hle.mp hcase),DiffTrace.numerator]
    field_simp
    ring
  · rw [if_neg hcase,if_neg (fun hc => hcase (hle.mpr hc))]
    push_cast
    ring

/-- **The residue of the diagonal is the coefficient of the model.** -/
theorem residue_model (J : Instance) (hK : 2 < K J) (hT : 1 ≤ T J) (j b : ℕ) {u : ℕ}
    (hu : 0 < u) :
    ∑ n ∈ range ((j+b+1)/2+1), DiffTrace.gaussianCoeff (truncated (T J) j b) n *
        (iteratedDeriv (j+b+1-2*n) (dnumerator J b u) 0 / ((j+b+1-2*n).factorial:ℂ))
      = (j.factorial:ℂ) * Exceptions.PairEuler.cQ J.D.q.primeFactors * (T J:ℂ) *
        DiffTrace.coeff (DiffTrace.numeratorD (K J) (T J) J.D.q j b *
          DiffTrace.twistExp (Real.log (u:ℝ)/T J)) (j+b+1) := by
  have hT0 : T J ≠ 0 := by intro h; rw [h] at hT; linarith
  have hTc : (T J:ℂ) ≠ 0 := by exact_mod_cast hT0
  have hm := model_analytic J hK hT b (Real.log (u:ℝ)/T J)
  have hgroup : DiffTrace.numeratorD (K J) (T J) J.D.q j b *
      DiffTrace.twistExp (Real.log (u:ℝ)/T J) =
      DiffTrace.normalizedH (T J) j * model J b (Real.log (u:ℝ)/T J) := by
    funext z
    simp only [DiffTrace.numeratorD,model,Pi.mul_apply]
    ring
  have hodd : ∀ k : ℕ, 2*(k/2) ≠ k →
      DiffTrace.coeff (DiffTrace.normalizedH (T J) j) k *
        DiffTrace.coeff (model J b (Real.log (u:ℝ)/T J)) (j+b+1-k) = 0 := by
    intro k hk
    rw [DiffTrace.H_coeff,DiffTrace.wave,if_neg hk]
    simp
  rw [hgroup,DiffTrace.coeff_mul _ (DiffTrace.H_analytic _ _) hm,
    DiffTrace.restrict_even _ _ hodd,Finset.mul_sum]
  refine sum_congr rfl fun n hn => ?_
  have hn' := mem_range.mp hn
  have hle : 2*n ≤ j+b+1 := by omega
  have hc : iteratedDeriv (j+b+1-2*n) (dnumerator J b u) 0 / ((j+b+1-2*n).factorial:ℂ)
      = DiffTrace.coeff (dnumerator J b u) (j+b+1-2*n) := rfl
  have hsub : (T J:ℂ)^(j+b+1-2*n) = (T J:ℂ)^(j+b+1) / (T J:ℂ)^(2*n) := by
    rw [eq_div_iff (pow_ne_zero _ hTc),← pow_add,Nat.sub_add_cancel hle]
  rw [hc,coeff_dnumerator J hK hT b hu,gauss_wave hT0,DiffTrace.H_coeff,hsub]
  field_simp
  ring

end QuadraticTwists.Arithmetic.RankResidueModel
