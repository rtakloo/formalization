import HilbertAdjointConvexity
import HilbertAdjointGammaQuotient

/-! Manuscript v1.tex §29, lines 6880–6886 and 6935–6939. The analytic
conductor of the adjoint lift is the bounded finite part `N` times the
archimedean part, which is `K^2` up to constants for the real adjoint
parameters. The functional equation on `Re s = -1` with the explicit
gamma quotients `Γ_ℝ(2-s)Γ_ℂ(k_v-s)/(Γ_ℝ(s+1)Γ_ℂ(s+k_v-1))` then gives
the polynomial bound of HilbertAdjointConvexity with no Stirling
hypothesis: the weight dependence `K^3` of the quotient is absorbed in
`Q = N K^2`. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Set Real Filter Topology Asymptotics Finset

theorem adjoint_gamma_product {V : Type} [Fintype V] (k : V → ℕ) (hk : ∀ v, 3 ≤ k v)
    (s : ℂ) (hs : s.re = -1) :
    ‖∏ v, adjointGammaQuotient (k v) s‖ ≤
      (∏ v, (k v:ℝ))^3 * (2 + |s.im|)^(5 * Fintype.card V) := by
  rw [norm_prod]
  refine (prod_le_prod (fun _ _ => norm_nonneg _)
    (fun v _ => adjoint_gamma_quotient (k v) (hk v) s hs)).trans_eq ?_
  rw [prod_mul_distrib,Finset.prod_pow,prod_const,card_univ,← pow_mul]

theorem adjoint_convexity_arch {V : Type} [Fintype V] (k : V → ℕ) (hk : ∀ v, 3 ≤ k v)
    (f f' : ℂ → ℂ) (hf : Differentiable ℂ f)
    (ε : ℂ) (hε : ‖ε‖ = 1) (N A K : ℝ) (weight : ∏ v, (k v:ℝ) = K)
    (hN : 1 ≤ N) (hK : 3 ≤ K) (cap : N ≤ K)
    (large : A * 6^(5 * Fintype.card V) ≤ K)
    (fe : ∀ s : ℂ, s.re = -1 → f s = ε * (N:ℂ)^(1/2 - s) *
      (∏ v, adjointGammaQuotient (k v) s) * f' (1-s))
    (right : ∀ z : ℂ, z.re = 2 → ‖f z‖ ≤ A)
    (right' : ∀ z : ℂ, z.re = 2 → ‖f' z‖ ≤ A)
    (order : ∃ c < π/3, ∃ B₁, f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓
      𝓟 (Complex.re ⁻¹' Ioo (-1) 2)] fun z => Real.exp (B₁ * Real.exp (c * |z.im|)))
    (z : ℂ) (h1 : 7/8 ≤ z.re) (h2 : z.re ≤ 2) (ht : |z.im| ≤ 2 * Real.log K^2) :
    ‖f z‖ ≤ K^((2*(5 * Fintype.card V)+7:ℕ):ℝ) := by
  have hK0 : 0 < K := by linarith
  have hP : 0 < K^2 := by positivity
  have hPc : ((K^2 : ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP.ne'
  have e3 : (K^2)^(3/2:ℝ) = K^3 := by
    rw [← Real.rpow_natCast K 2,← Real.rpow_mul hK0.le,← Real.rpow_natCast K 3]
    norm_num
  refine adjoint_convexity_power f f'
    (fun s => ((K^2 : ℝ):ℂ)^(-(1/2 - s)) * ∏ v, adjointGammaQuotient (k v) s)
    hf ε hε (N * K^2) A 1 K (5 * Fintype.card V) ?_ hK ?_ ?_ ?_ right right' ?_ order
    z h1 h2 ht
  · nlinarith [one_le_pow₀ (by linarith : (1:ℝ) ≤ K) (n := 2)]
  · calc N * K^2 ≤ K * K^2 := mul_le_mul_of_nonneg_right cap hP.le
      _ = K^3 := by ring
  · rw [max_self,mul_one]; exact large
  · intro s hs
    rw [fe s hs,Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (by linarith) hP.le]
    have c : ((K^2 : ℝ):ℂ)^(1/2 - s) * ((K^2 : ℝ):ℂ)^(-(1/2 - s)) = 1 := by
      rw [← Complex.cpow_add _ _ hPc,add_neg_cancel,Complex.cpow_zero]
    symm
    calc ε * ((N:ℂ)^(1/2 - s) * ((K^2 : ℝ):ℂ)^(1/2 - s)) *
          (((K^2 : ℝ):ℂ)^(-(1/2 - s)) * ∏ v, adjointGammaQuotient (k v) s) * f' (1-s)
        = ε * (N:ℂ)^(1/2 - s) * (((K^2 : ℝ):ℂ)^(1/2 - s) * ((K^2 : ℝ):ℂ)^(-(1/2 - s))) *
          (∏ v, adjointGammaQuotient (k v) s) * f' (1-s) := by ring
      _ = _ := by rw [c,mul_one]
  · intro s hs
    have r : (-(1/2 - s)).re = -(3/2:ℝ) := by
      rw [Complex.neg_re,Complex.sub_re,hs,
        show (1/2:ℂ) = ((1/2:ℝ):ℂ) by push_cast; ring,Complex.ofReal_re]
      norm_num
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hP,r,Real.rpow_neg hP.le,e3,one_mul]
    have g := adjoint_gamma_product k hk s hs
    rw [weight] at g
    have k3 : 0 < K^3 := by positivity
    calc (K^3)⁻¹ * ‖∏ v, adjointGammaQuotient (k v) s‖
        ≤ (K^3)⁻¹ * (K^3 * (2 + |s.im|)^(5 * Fintype.card V)) :=
          mul_le_mul_of_nonneg_left g (inv_pos.mpr k3).le
      _ = (2 + |s.im|)^(5 * Fintype.card V) := by
          rw [← mul_assoc,inv_mul_cancel₀ k3.ne',one_mul]

end QuadraticTwists.Hilbert.Hecke
