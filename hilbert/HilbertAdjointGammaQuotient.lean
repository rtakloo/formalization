import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! Manuscript v1.tex §29, lines 6884–6886 and 6935–6939. The real
adjoint parameter is a sign character and a two-dimensional parameter of
angular weight `2(k_v-1)`, with factor `Γ_ℝ(s+1) Γ_ℂ(s+k_v-1)`. On the
line `Re s = -1` the gamma quotient of the functional equation,
`Γ_ℝ(2-s) Γ_ℂ(k-s) / (Γ_ℝ(s+1) Γ_ℂ(s+k-1))`, is bounded by
`k^3 (2+|t|)^5`, by the reflection formula and the recursion; no Stirling
asymptotics are needed. This is the `stirling` input of
HilbertAdjointConvexity, with the weight dependence `k^3` explicit
(three halves of the archimedean conductor exponent). -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Complex Real
open scoped ComplexConjugate

theorem gamma_half_line (u : ℝ) :
    ‖Complex.Gamma (1/2 + u*I)‖^2 = π / Real.cosh (π*u) := by
  have h := Complex.Gamma_mul_Gamma_one_sub (1/2 + u*I)
  have c : (1:ℂ) - (1/2 + u*I) = conj (1/2 + u*I) := by
    simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,map_div₀,map_one,map_ofNat]
    ring
  rw [c,Complex.Gamma_conj] at h
  have n := congrArg norm h
  have s : Complex.sin (π * (1/2 + u*I)) = Complex.cosh ((π*u : ℝ)) := by
    rw [show (π:ℂ) * (1/2 + u*I) = ((π*u : ℝ):ℂ) * I + π/2 by push_cast; ring,
      Complex.sin_add_pi_div_two,Complex.cos_mul_I]
  rw [norm_mul,Complex.norm_conj,norm_div,s,← Complex.ofReal_cosh,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg pi_pos.le,
    Real.norm_of_nonneg (Real.cosh_pos _).le] at n
  rw [sq]
  exact n

theorem gamma_imag_line (u : ℝ) (hu : u ≠ 0) :
    |u| * ‖Complex.Gamma (u*I)‖^2 * |Real.sinh (π*u)| = π := by
  have hz : (-((u:ℂ)*I)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hu) Complex.I_ne_zero)
  have h := Complex.Gamma_mul_Gamma_one_sub (u*I)
  have c : (1:ℂ) - u*I = -(u*I) + 1 := by ring
  rw [c,Complex.Gamma_add_one _ hz] at h
  have cc : (-((u:ℂ)*I)) = conj ((u:ℂ)*I) := by
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
    ring
  rw [cc,Complex.Gamma_conj] at h
  have n := congrArg norm h
  have s : Complex.sin (π * (u*I)) = ((Real.sinh (π*u) : ℝ):ℂ) * I := by
    rw [show (π:ℂ) * (u*I) = ((π*u : ℝ):ℂ) * I by push_cast; ring,Complex.sin_mul_I,
      Complex.ofReal_sinh]
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj,norm_mul,Complex.norm_real,
    Complex.norm_I,mul_one,norm_div,s,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg pi_pos.le,Real.norm_eq_abs,Real.norm_eq_abs] at n
  have sh : |Real.sinh (π*u)| ≠ 0 :=
    abs_ne_zero.mpr fun h0 => hu (by
      have := Real.sinh_eq_zero.mp h0
      exact (mul_eq_zero.mp this).resolve_left pi_pos.ne')
  rw [eq_div_iff sh] at n
  refine Eq.trans ?_ n
  ring

theorem gamma_half_le (u : ℝ) (hu : u ≠ 0) :
    ‖Complex.Gamma (1/2 + u*I)‖^2 ≤ |u| * ‖Complex.Gamma (u*I)‖^2 := by
  rw [gamma_half_line,div_le_iff₀ (Real.cosh_pos _)]
  have ab : |Real.sinh (π*u)| ≤ Real.cosh (π*u) := by
    refine abs_le.mpr ⟨?_,(Real.sinh_lt_cosh _).le⟩
    have := Real.cosh_add_sinh (π*u)
    linarith [Real.exp_pos (π*u)]
  calc π = |u| * ‖Complex.Gamma (u*I)‖^2 * |Real.sinh (π*u)| := (gamma_imag_line u hu).symm
    _ ≤ |u| * ‖Complex.Gamma (u*I)‖^2 * Real.cosh (π*u) :=
      mul_le_mul_of_nonneg_left ab (by positivity)

theorem gamma_three_half (u : ℝ) (hu : u ≠ 0) :
    ‖Complex.Gamma (3/2 + u*I)‖ ≤ (1/2 + |u|) * (1 + |u|) * ‖Complex.Gamma (u*I)‖ := by
  have ne : (1/2 + u*I : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
  rw [show (3/2 + u*I : ℂ) = (1/2 + u*I) + 1 by ring,Complex.Gamma_add_one _ ne,norm_mul,
    mul_assoc]
  have n1 : ‖(1/2 + u*I : ℂ)‖ ≤ 1/2 + |u| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs]
    norm_num
  have n2 : ‖Complex.Gamma (1/2 + u*I)‖ ≤ (1 + |u|) * ‖Complex.Gamma (u*I)‖ := by
    by_contra hc
    push_neg at hc
    have a := pow_lt_pow_left₀ hc (by positivity) two_ne_zero
    have b := gamma_half_le u hu
    have g0 : 0 ≤ ‖Complex.Gamma (u*I)‖^2 := by positivity
    have u0 : 0 ≤ |u| := abs_nonneg u
    have : |u| * ‖Complex.Gamma (u*I)‖^2 ≤ ((1 + |u|) * ‖Complex.Gamma (u*I)‖)^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) g0
    linarith
  exact mul_le_mul n1 n2 (norm_nonneg _) (by positivity)

theorem gamma_three_shift (z : ℂ) (hz : 0 < z.re) :
    Complex.Gamma (z+3) = (z+2) * (z+1) * z * Complex.Gamma z := by
  have h0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have h1 : z + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this; linarith
  have h2 : z + 2 ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this; linarith
  have e0 := Complex.Gamma_add_one z h0
  have e1 : Complex.Gamma (z+2) = (z+1) * Complex.Gamma (z+1) := by
    rw [show z+2 = z+1+1 by ring]; exact Complex.Gamma_add_one _ h1
  have e2 : Complex.Gamma (z+3) = (z+2) * Complex.Gamma (z+2) := by
    rw [show z+3 = z+2+1 by ring]; exact Complex.Gamma_add_one _ h2
  rw [e2,e1,e0]; ring

theorem gammaR_left_edge (t : ℝ) (ht : t ≠ 0) :
    ‖Complex.Gammaℝ (3 - t*I)‖ ≤ (2 + |t|)^2 * ‖Complex.Gammaℝ (t*I)‖ := by
  have r1 : (-(3 - (t:ℂ)*I)/2).re = -(3/2:ℝ) := by
    rw [show -(3 - (t:ℂ)*I)/2 = ((-(3/2):ℝ):ℂ) + ((t/2:ℝ):ℂ)*I by push_cast; ring]
    simp
  have r2 : (-((t:ℂ)*I)/2).re = (0:ℝ) := by
    rw [show -((t:ℂ)*I)/2 = ((-t/2:ℝ):ℂ)*I by push_cast; ring]
    simp
  have a1 : ((3:ℂ) - t*I)/2 = 3/2 + ((-t/2 : ℝ):ℂ)*I := by push_cast; ring
  have a2 : ((t:ℂ)*I)/2 = conj (((-t/2 : ℝ):ℂ)*I) := by
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
    push_cast; ring
  rw [Complex.Gammaℝ_def,Complex.Gammaℝ_def,norm_mul,norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos pi_pos,Complex.norm_cpow_eq_rpow_re_of_pos pi_pos,
    r1,r2,Real.rpow_zero,one_mul,a1,a2,Complex.Gamma_conj,Complex.norm_conj]
  have hu : -t/2 ≠ 0 := by
    intro h
    exact ht (by linarith)
  have g := gamma_three_half (-t/2) hu
  have au : |-t/2| = |t|/2 := by rw [neg_div,abs_neg,abs_div]; norm_num
  rw [au] at g
  have p1 : π^(-(3/2:ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by norm_num)
  have t0 : 0 ≤ |t| := abs_nonneg t
  have G0 : 0 ≤ ‖Complex.Gamma (((-t/2 : ℝ):ℂ)*I)‖ := norm_nonneg _
  calc π^(-(3/2:ℝ)) * ‖Complex.Gamma (3/2 + ((-t/2 : ℝ):ℂ)*I)‖
      ≤ 1 * ((1/2 + |t|/2) * (1 + |t|/2) * ‖Complex.Gamma (((-t/2 : ℝ):ℂ)*I)‖) :=
        mul_le_mul p1 g (norm_nonneg _) zero_le_one
    _ ≤ (2 + |t|)^2 * ‖Complex.Gamma (((-t/2 : ℝ):ℂ)*I)‖ := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (by nlinarith) G0

theorem gammaC_left_edge (a t : ℝ) (ha : 0 < a) :
    ‖Complex.Gammaℂ (a + 3 - t*I)‖ ≤ (a + 2 + |t|)^3 * ‖Complex.Gammaℂ (a + t*I)‖ := by
  have tp : (2 * (π:ℂ)) = ((2*π : ℝ):ℂ) := by push_cast; rfl
  have p0 : 0 < 2*π := by positivity
  have r1 : (-((a:ℂ) + 3 - t*I)).re = -(a+3) := by simp
  have r2 : (-((a:ℂ) + t*I)).re = -a := by simp
  have z3 : (a:ℂ) + 3 - t*I = ((a:ℂ) - t*I) + 3 := by ring
  have zc : (a:ℂ) + t*I = conj ((a:ℂ) - t*I) := by
    simp only [map_sub,map_mul,Complex.conj_ofReal,Complex.conj_I]
    ring
  have zre : 0 < ((a:ℂ) - t*I).re := by simpa using ha
  have nb (c : ℝ) (h0 : 0 ≤ c) (h2 : c ≤ 2) : ‖(a:ℂ) - t*I + (c:ℂ)‖ ≤ a + 2 + |t| := by
    rw [show (a:ℂ) - t*I + (c:ℂ) = ((a+c:ℝ):ℂ) - t*I by push_cast; ring]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    linarith
  have n2 : ‖(a:ℂ) - t*I + 2‖ ≤ a + 2 + |t| := by
    have := nb 2 (by norm_num) le_rfl
    push_cast at this
    exact this
  have n1 : ‖(a:ℂ) - t*I + 1‖ ≤ a + 2 + |t| := by
    have := nb 1 (by norm_num) (by norm_num)
    push_cast at this
    exact this
  have n0 : ‖(a:ℂ) - t*I‖ ≤ a + 2 + |t| := by
    have := nb 0 le_rfl (by norm_num)
    rw [Complex.ofReal_zero,add_zero] at this
    exact this
  rw [Complex.Gammaℂ_def,Complex.Gammaℂ_def,norm_mul,norm_mul,norm_mul,norm_mul,tp,
    Complex.norm_cpow_eq_rpow_re_of_pos p0,Complex.norm_cpow_eq_rpow_re_of_pos p0,r1,r2,
    z3,zc,Complex.Gamma_conj,Complex.norm_conj,gamma_three_shift _ zre,norm_mul,norm_mul,
    norm_mul]
  have pw : (2*π)^(-(a+3)) ≤ (2*π)^(-a) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) (by linarith)
  have q0 : 0 ≤ (2*π)^(-a) := Real.rpow_nonneg p0.le _
  have b0 : 0 ≤ a + 2 + |t| := by positivity
  have prod : ‖(a:ℂ) - t*I + 2‖ * ‖(a:ℂ) - t*I + 1‖ * ‖(a:ℂ) - t*I‖ ≤ (a + 2 + |t|)^3 := by
    calc _ ≤ (a + 2 + |t|) * (a + 2 + |t|) * (a + 2 + |t|) :=
          mul_le_mul (mul_le_mul n2 n1 (norm_nonneg _) b0) n0 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have G0 : 0 ≤ ‖Complex.Gamma ((a:ℂ) - t*I)‖ := norm_nonneg _
  calc ‖(2:ℂ)‖ * (2*π)^(-(a+3)) * (‖(a:ℂ) - t*I + 2‖ * ‖(a:ℂ) - t*I + 1‖ * ‖(a:ℂ) - t*I‖ *
        ‖Complex.Gamma ((a:ℂ) - t*I)‖)
      ≤ ‖(2:ℂ)‖ * (2*π)^(-a) * ((a + 2 + |t|)^3 * ‖Complex.Gamma ((a:ℂ) - t*I)‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left pw (norm_nonneg _))
          (mul_le_mul_of_nonneg_right prod G0) (by positivity) (by positivity)
    _ = _ := by ring

/-- The gamma quotient `γ(1-s)/γ(s)` for `γ(s) = Γ_ℝ(s+1) Γ_ℂ(s+k-1)`, the real adjoint
factor of the discrete series of weight `k`. -/
def adjointGammaQuotient (k : ℕ) (s : ℂ) : ℂ :=
  Complex.Gammaℝ (2 - s) * Complex.Gammaℂ (k - s) /
    (Complex.Gammaℝ (s + 1) * Complex.Gammaℂ (s + k - 1))

theorem adjoint_gamma_quotient (k : ℕ) (hk : 3 ≤ k) (s : ℂ) (hs : s.re = -1) :
    ‖adjointGammaQuotient k s‖ ≤ (k:ℝ)^3 * (2 + |s.im|)^5 := by
  have key : ∀ t : ℝ, ‖adjointGammaQuotient k (-1 + t*I)‖ ≤ (k:ℝ)^3 * (2 + |t|)^5 := by
    intro t
    have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
    unfold adjointGammaQuotient
    rw [show (2:ℂ) - (-1 + t*I) = 3 - t*I by ring,
      show (k:ℂ) - (-1 + t*I) = (((k:ℝ) - 2 : ℝ):ℂ) + 3 - t*I by push_cast; ring,
      show (-1 + (t:ℂ)*I) + 1 = t*I by ring,
      show (-1 + (t:ℂ)*I) + k - 1 = (((k:ℝ) - 2 : ℝ):ℂ) + t*I by push_cast; ring]
    by_cases ht : t = 0
    · have z : Complex.Gammaℝ ((t:ℂ)*I) = 0 := by
        rw [ht,Complex.ofReal_zero,zero_mul,Complex.Gammaℝ_def]
        simp [Complex.Gamma_zero]
      rw [z,zero_mul,div_zero,norm_zero]
      positivity
    have R := gammaR_left_edge t ht
    have C := gammaC_left_edge ((k:ℝ) - 2) t (by linarith)
    rw [show (k:ℝ) - 2 + 2 = k by ring] at C
    have t0 : 0 ≤ |t| := abs_nonneg t
    have kt : ((k:ℝ) + |t|)^3 ≤ (k:ℝ)^3 * (2 + |t|)^3 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) 3
    rw [norm_div,norm_mul,norm_mul]
    refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
    calc ‖Complex.Gammaℝ (3 - t*I)‖ * ‖Complex.Gammaℂ ((((k:ℝ) - 2 : ℝ):ℂ) + 3 - t*I)‖
        ≤ ((2 + |t|)^2 * ‖Complex.Gammaℝ (t*I)‖) *
          (((k:ℝ) + |t|)^3 * ‖Complex.Gammaℂ ((((k:ℝ) - 2 : ℝ):ℂ) + t*I)‖) :=
          mul_le_mul R C (norm_nonneg _) (by positivity)
      _ ≤ ((2 + |t|)^2 * ‖Complex.Gammaℝ (t*I)‖) *
          (((k:ℝ)^3 * (2 + |t|)^3) * ‖Complex.Gammaℂ ((((k:ℝ) - 2 : ℝ):ℂ) + t*I)‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right kt (norm_nonneg _))
            (by positivity)
      _ = _ := by ring
  have hs' : s = -1 + (s.im:ℂ)*I := Complex.ext (by simp [hs]) (by simp)
  have := key s.im
  rw [← hs'] at this
  exact this

end QuadraticTwists.Hilbert.Hecke
