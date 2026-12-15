import QuadraticTwists.ListCrossLocal
import QuadraticTwists.LaplaceLine

/-!
# Opening the mollifier weights (§20.3, TeX 3809–3821)

For local entries bounded by C/p, a smooth compactly supported real profile h and U > 0,

  ∑_{d,e} F(d,e) h(log d/U) h(log e/U)
    = (2π)^{-2} ∬ ĥ(1+it) ĥ(1+iu) ∑_{d,e} F(d,e) d^{-(1+it)/U} e^{-(1+iu)/U} dt du,

the integral being over ℝ² with Lebesgue measure. This is the manuscript's "inversion on
Re z = Re w = 1 with s = z/U, v = w/U"; the exchange of the sum and the double integral
(Fubini–Tonelli for the absolutely convergent F-series) is proved here.
-/

noncomputable section
namespace QuadraticTwists.Exceptions.PairEuler
open Complex MeasureTheory Exceptions.Laplace
open scoped ContDiff

/-- On Re w = c ≠ 0 the size of d^{-w} depends only on c (also for d = 0). -/
lemma norm_cpow_line (d : ℕ) {w w' : ℂ} (hw : w.re = w'.re) (h0 : w.re ≠ 0) :
    ‖(d:ℂ)^(-w)‖ = ‖(d:ℂ)^(-w')‖ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h1 : -w ≠ 0 := fun h => h0 (by simpa using congrArg Complex.re h)
    have h2 : -w' ≠ 0 := fun h => h0 (by rw [hw]; simpa using congrArg Complex.re h)
    simp [Complex.zero_cpow h1, Complex.zero_cpow h2]
  · rw [Complex.norm_natCast_cpow_of_pos hd, Complex.norm_natCast_cpow_of_pos hd]
    simp [hw]

lemma exp_eq_cpow {d : ℕ} (hd : d ≠ 0) (z : ℂ) {U : ℝ} :
    cexp (-z * ((Real.log d / U : ℝ) : ℂ)) = (d:ℂ)^(-(z/U)) := by
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd
  rw [Complex.cpow_def_of_ne_zero hd']
  congr 1
  rw [show (d:ℂ) = ((d:ℝ):ℂ) by simp, ← Complex.ofReal_log (Nat.cast_nonneg d)]
  push_cast
  ring

/-- **Opening the weights by Laplace inversion and exchanging sum and integrals.** -/
theorem listcross_open {α α' γ : ℕ → ℂ} {C : ℝ}
    (hb : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ C/p ∧ ‖α' p‖ ≤ C/p ∧ ‖γ p‖ ≤ C/p)
    {h : ℝ → ℝ} (hd : ContDiff ℝ ∞ h) (hs : HasCompactSupport h) {U : ℝ} (hU : 0 < U) :
    ∑' x : ℕ × ℕ, pairF α α' γ x.1 x.2 * (h (Real.log x.1 / U) : ℂ) * (h (Real.log x.2 / U) : ℂ)
      = ((1/(2*Real.pi))^2 : ℝ) * ∫ q : ℝ × ℝ, lap h (1 + q.1*I) * lap h (1 + q.2*I) *
          ∑' x : ℕ × ℕ, pairF α α' γ x.1 x.2 * (x.1:ℂ)^(-((1 + q.1*I)/U)) *
            (x.2:ℂ)^(-((1 + q.2*I)/U)) := by
  set L : ℝ → ℂ := fun t => lap h (1 + t*I)
  have hLi : Integrable L := lap_integrable_line hd hs 1
  have hLc : Continuous L := lap_continuous_line hd hs 1
  set s0 : ℂ := ((1/U : ℝ) : ℂ)
  have hs0 : 0 < s0.re := by simp [s0]; positivity
  -- absolute summability at s = v = 1/U
  set c : ℕ × ℕ → ℝ := fun x => ‖pairF α α' γ x.1 x.2 * (x.1:ℂ)^(-s0) * (x.2:ℂ)^(-s0)‖
  have hc : Summable c := by
    have := pairF_summable (fun p => α p * (p:ℂ)^(-s0)) (fun p => α' p * (p:ℂ)^(-s0))
      (fun p => γ p * ((p:ℂ)^(-s0) * (p:ℂ)^(-s0))) (pairD_summable hb hs0 hs0)
    refine this.congr fun x => ?_
    simp only [c]; rw [← pairF_twist]
  -- the terms
  set T : ℕ × ℕ → ℝ × ℝ → ℂ := fun x q => L q.1 * L q.2 *
    (pairF α α' γ x.1 x.2 * (x.1:ℂ)^(-((1 + q.1*I)/U)) * (x.2:ℂ)^(-((1 + q.2*I)/U)))
  have hre : ∀ t : ℝ, ((1 + t*I)/U : ℂ).re = s0.re := by
    intro t; simp [s0, Complex.div_re]
  have hre0 : s0.re ≠ 0 := hs0.ne'
  have hnormT : ∀ x q, ‖T x q‖ = c x * (‖L q.1‖ * ‖L q.2‖) := by
    intro x q
    simp only [T, c, norm_mul]
    rw [norm_cpow_line x.1 (hre q.1) (by rw [hre]; exact hre0),
      norm_cpow_line x.2 (hre q.2) (by rw [hre]; exact hre0)]
    ring
  have hcont : ∀ x, Continuous (T x) := by
    intro x
    have hne : ∀ t : ℝ, -((1 + t*I)/(U:ℂ)) ≠ 0 := by
      intro t h0
      have := congrArg Complex.re h0
      have h' := hre t
      simp only [Complex.neg_re, Complex.zero_re, neg_eq_zero] at this
      rw [this] at h'; exact hre0 h'.symm
    simp only [T]
    refine (((hLc.comp continuous_fst).mul (hLc.comp continuous_snd)).mul
      ((continuous_const.mul ?_).mul ?_))
    · exact Continuous.const_cpow (by fun_prop) (.inr fun q => hne q.1)
    · exact Continuous.const_cpow (by fun_prop) (.inr fun q => hne q.2)
  have hLL : Integrable (fun q : ℝ × ℝ => ‖L q.1‖ * ‖L q.2‖) (volume.prod volume) :=
    hLi.norm.mul_prod hLi.norm
  have hTint : ∀ x, Integrable (T x) (volume.prod volume) := by
    intro x
    refine Integrable.mono' (hLL.const_mul (c x)) (hcont x).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => (hnormT x q).le)
  have hTsum : Summable fun x => ∫ q, ‖T x q‖ ∂(volume.prod volume) := by
    have : ∀ x, ∫ q, ‖T x q‖ ∂(volume.prod volume) =
        c x * ∫ q : ℝ × ℝ, ‖L q.1‖ * ‖L q.2‖ ∂(volume.prod volume) := by
      intro x; simp_rw [hnormT]; rw [integral_const_mul]
    simp_rw [this]
    exact hc.mul_right _
  have hswap := integral_tsum_of_summable_integral_norm hTint hTsum
  -- each term is an integral
  have hterm : ∀ x : ℕ × ℕ, pairF α α' γ x.1 x.2 * (h (Real.log x.1 / U) : ℂ) *
      (h (Real.log x.2 / U) : ℂ) =
      ((1/(2*Real.pi))^2 : ℝ) * ∫ q, T x q ∂(volume.prod volume) := by
    intro x
    by_cases h0 : x.1 = 0 ∨ x.2 = 0
    · have hF : pairF α α' γ x.1 x.2 = 0 := by
        unfold pairF
        rw [if_neg]
        rintro ⟨h1, h2⟩
        rcases h0 with h0 | h0
        · exact not_squarefree_zero (h0 ▸ h1)
        · exact not_squarefree_zero (h0 ▸ h2)
      simp [T, hF]
    push_neg at h0
    have i1 := laplace_inversion hd hs 1 (Real.log x.1 / U)
    have i2 := laplace_inversion hd hs 1 (Real.log x.2 / U)
    rw [i1, i2]
    have hprod := integral_prod_mul (μ := volume) (ν := volume)
      (fun t : ℝ => L t * cexp (-((1:ℝ) + t*I) * ((Real.log x.1 / U : ℝ) : ℂ)))
      (fun t : ℝ => L t * cexp (-((1:ℝ) + t*I) * ((Real.log x.2 / U : ℝ) : ℂ)))
    simp only [L] at hprod
    have e1 : ∀ t : ℝ, cexp (-(((1:ℝ):ℂ) + t*I) * ((Real.log x.1 / U : ℝ) : ℂ)) =
        (x.1:ℂ)^(-((1 + t*I)/U)) := fun t => by
      rw [exp_eq_cpow h0.1]; push_cast; ring_nf
    have e2 : ∀ t : ℝ, cexp (-(((1:ℝ):ℂ) + t*I) * ((Real.log x.2 / U : ℝ) : ℂ)) =
        (x.2:ℂ)^(-((1 + t*I)/U)) := fun t => by
      rw [exp_eq_cpow h0.2]; push_cast; ring_nf
    simp only [e1, e2] at hprod
    have hT : ∫ q, T x q ∂(volume.prod volume) = pairF α α' γ x.1 x.2 *
        ((∫ t : ℝ, lap h (1 + t*I) * (x.1:ℂ)^(-((1 + t*I)/U))) *
          ∫ t : ℝ, lap h (1 + t*I) * (x.2:ℂ)^(-((1 + t*I)/U))) := by
      rw [← hprod, ← integral_const_mul]
      congr 1; funext q; simp only [T, L]; ring
    rw [hT]
    simp only [e1, e2]
    push_cast
    ring
  rw [tsum_congr hterm, tsum_mul_left, hswap]
  congr 1
  congr 1
  funext q
  simp only [T]
  rw [tsum_mul_left]

end QuadraticTwists.Exceptions.PairEuler
