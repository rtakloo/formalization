import HilbertAdjointFullGrowth
import Mathlib.Data.Real.Pi.Bounds

/-! Manuscript v1.tex §29, lines 6935–6939, "the standard polynomial
bound from the functional equation and Stirling". Phragmén–Lindelöf
needs an a priori growth bound in the strip. The literature gives it as
finite order: the adjoint lift is an automorphic `L`-function on
`GL₃`, entire of order one, so `|L(s)| ≤ C exp(a |s|^2)` in the strip
`-1 < Re s < 2`. This module converts such a bound into the double
exponential hypothesis of Mathlib's `PhragmenLindelof.vertical_strip`
with rate `1 < π/3`, and restates the growth clause of
HilbertAdjointDensityRow with the finite order input. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter Topology Finset Asymptotics
open scoped Classical
variable {F : Type} [Field F] [NumberField F]

theorem strip_order_of_quadratic (f : ℂ → ℂ) (C a : ℝ) (ha : 0 ≤ a)
    (h : ∀ z : ℂ, -1 < z.re → z.re < 2 → ‖f z‖ ≤ C * Real.exp (a * ‖z‖^2)) :
    ∃ c < Real.pi/3, ∃ B₁, f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓
      𝓟 (Complex.re ⁻¹' Set.Ioo (-1) 2)] fun z => Real.exp (B₁ * Real.exp (c * |z.im|)) := by
  refine ⟨1,by linarith [Real.pi_gt_three],8*a,IsBigO.of_bound C
    (eventually_inf_principal.mpr (Eventually.of_forall fun z hz => ?_))⟩
  obtain ⟨h1,h2⟩ := Set.mem_Ioo.mp hz
  have hz' := h z h1 h2
  have hC : 0 ≤ C :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hz') (Real.exp_pos _)
  have t0 : 0 ≤ |z.im| := abs_nonneg _
  have nz : ‖z‖ ≤ 2 + |z.im| := by
    have := Complex.norm_le_abs_re_add_abs_im z
    have : |z.re| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
    linarith
  have sq : ‖z‖^2 ≤ 8 * Real.exp (1 * |z.im|) := by
    have q := Real.quadratic_le_exp_of_nonneg t0
    have : ‖z‖^2 ≤ (2 + |z.im|)^2 := pow_le_pow_left₀ (norm_nonneg _) nz 2
    rw [one_mul]
    nlinarith
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine hz'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC)
  calc a * ‖z‖^2 ≤ a * (8 * Real.exp (1 * |z.im|)) := mul_le_mul_of_nonneg_left sq ha
    _ = 8 * a * Real.exp (1 * |z.im|) := by ring

theorem adjoint_full_growth_order {V : Type} [Fintype V] (E : Finset (FinitePlace F))
    (a : FinitePlace F → ℂˣ) (ha : ∀ w ∉ E, ‖(a w:ℂ)‖ = 1)
    (β : FinitePlace F × Fin 3 → ℂ) (hb : ∀ j, j.1 ∈ E → ‖β j‖ ≤ 1)
    (k : V → ℕ) (hk : ∀ v, 3 ≤ k v) (full : ℂ → ℂ) (hf : Differentiable ℂ full)
    (ε : ℂ) (hε : ‖ε‖ = 1) (N K : ℝ) (weight : ∏ v, (k v:ℝ) = K)
    (hN : 1 ≤ N) (hK : 3 ≤ K) (cap : N ≤ K)
    (large : Real.exp (adjointLogCap E 2) * (4/3:ℝ)^(E.card*3) *
      6^(5 * Fintype.card V) ≤ K)
    (fe : ∀ s : ℂ, s.re = -1 → full s = ε * (N:ℂ)^(1/2 - s) *
      (∏ v, adjointGammaQuotient (k v) s) * full (1-s))
    (euler : ∀ z : ℂ, 1 < z.re → HasProd (fun w : {w : FinitePlace F // w ∉ E} =>
      adjointEulerFactor w.val (a w.val) z) (full z * adjointDeletion E β z))
    (C c : ℝ) (hc : 0 ≤ c)
    (order : ∀ z : ℂ, -1 < z.re → z.re < 2 → ‖full z‖ ≤ C * Real.exp (c * ‖z‖^2)) :
    ∀ z : ℂ, 7/8 ≤ z.re → z.re ≤ 2 → |z.im| ≤ 2 * Real.log K^2 →
      ‖full z‖ ≤ K^((2*(5 * Fintype.card V)+7:ℕ):ℝ) :=
  adjoint_full_growth E a ha β hb k hk full hf ε hε N K weight hN hK cap large fe euler
    (strip_order_of_quadratic full C c hc order)

end QuadraticTwists.Hilbert.Hecke
