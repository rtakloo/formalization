import HilbertAdjointDensityRow
import HilbertAdjointRightEdge
import HilbertAdjointConvexityArch

/-! Manuscript v1.tex §29, lines 6935–6940. "Absolute convergence on
`Re s = 2`, the degree-three functional equation on `Re s = -1` and
Phragmén–Lindelöf"; "the finitely many deleted factors cost a bounded
amount". The full adjoint function is the deleted Euler product divided
by the finitely many deleted inverse factors, which are at least `3/4`
in absolute value on `Re s ≥ 2`. Hence the full function is bounded on
`Re s = 2` by the right-edge bound of HilbertAdjointRightEdge times
`(4/3)^(3 #S₀)`, and the growth hypothesis `K^G` of
HilbertAdjointDensityRow holds with `G = 10 d + 7`. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter Topology Finset Asymptotics
open scoped Classical
variable {F : Type} [Field F] [NumberField F]

theorem adjoint_deletion_lower (E : Finset (FinitePlace F)) (β : FinitePlace F × Fin 3 → ℂ)
    (hb : ∀ j, j.1 ∈ E → ‖β j‖ ≤ 1) (s : ℂ) (hs : 2 ≤ s.re) :
    (3/4:ℝ)^(E.card*3) ≤ ‖adjointDeletion E β s‖ := by
  unfold adjointDeletion
  rw [norm_prod]
  refine (le_of_eq ?_).trans (prod_le_prod (f := fun _ => (3/4:ℝ)) (fun _ _ => by norm_num) ?_)
  · rw [prod_const,card_product,card_univ,Fintype.card_fin]
  intro j hj
  have hj' := (mem_product.mp hj).1
  have hq : (2:ℝ) ≤ (Ideal.absNorm j.1.maximalIdeal.asIdeal:ℝ) := by
    exact_mod_cast (show 2 ≤ Ideal.absNorm j.1.maximalIdeal.asIdeal from
      NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm j.1.maximalIdeal)
  have pw : ‖adjointPrimePower j.1 s‖ ≤ 1/4 := by
    rw [(adjoint_prime_decay j.1 s (by linarith)).1]
    have q0 : 0 < (Ideal.absNorm j.1.maximalIdeal.asIdeal:ℝ) := by linarith
    have a1 : (Ideal.absNorm j.1.maximalIdeal.asIdeal:ℝ)^(-s.re) ≤
        (Ideal.absNorm j.1.maximalIdeal.asIdeal:ℝ)^(-(2:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have a2 : (Ideal.absNorm j.1.maximalIdeal.asIdeal:ℝ)^(-(2:ℝ)) ≤ 1/4 := by
      rw [Real.rpow_neg q0.le,Real.rpow_two]
      have h4 : (4:ℝ) ≤ (Ideal.absNorm j.1.maximalIdeal.asIdeal:ℝ)^2 := by nlinarith
      exact (inv_anti₀ (by norm_num) h4).trans_eq (by norm_num)
    exact a1.trans a2
  have sub := norm_sub_norm_le (1:ℂ) (β j * adjointPrimePower j.1 s)
  rw [norm_one,norm_mul] at sub
  have small : ‖β j‖ * ‖adjointPrimePower j.1 s‖ ≤ 1 * (1/4) :=
    mul_le_mul (hb j hj') pw (norm_nonneg _) zero_le_one
  linarith

theorem adjoint_full_right_edge (E : Finset (FinitePlace F)) (a : FinitePlace F → ℂˣ)
    (ha : ∀ w ∉ E, ‖(a w:ℂ)‖ = 1) (β : FinitePlace F × Fin 3 → ℂ)
    (hb : ∀ j, j.1 ∈ E → ‖β j‖ ≤ 1) (full : ℂ → ℂ) (z : ℂ) (hz : z.re = 2)
    (hp : HasProd (fun w : {w : FinitePlace F // w ∉ E} =>
      adjointEulerFactor w.val (a w.val) z) (full z * adjointDeletion E β z)) :
    ‖full z‖ ≤ Real.exp (adjointLogCap E 2) * (4/3:ℝ)^(E.card*3) := by
  have h := adjoint_right_edge E a ha z hz _ hp
  rw [norm_mul] at h
  have low := adjoint_deletion_lower E β hb z hz.ge
  have step : ‖full z‖ * (3/4:ℝ)^(E.card*3) ≤ Real.exp (adjointLogCap E 2) :=
    (mul_le_mul_of_nonneg_left low (norm_nonneg _)).trans h
  calc ‖full z‖ = ‖full z‖ * (3/4:ℝ)^(E.card*3) * (4/3:ℝ)^(E.card*3) := by
        rw [mul_assoc,← mul_pow]; norm_num
    _ ≤ Real.exp (adjointLogCap E 2) * (4/3:ℝ)^(E.card*3) :=
        mul_le_mul_of_nonneg_right step (by positivity)

theorem adjoint_full_growth {V : Type} [Fintype V] (E : Finset (FinitePlace F))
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
    (order : ∃ c < Real.pi/3, ∃ B₁, full =O[comap (_root_.abs ∘ Complex.im) atTop ⊓
      𝓟 (Complex.re ⁻¹' Set.Ioo (-1) 2)] fun z => Real.exp (B₁ * Real.exp (c * |z.im|))) :
    ∀ z : ℂ, 7/8 ≤ z.re → z.re ≤ 2 → |z.im| ≤ 2 * Real.log K^2 →
      ‖full z‖ ≤ K^((2*(5 * Fintype.card V)+7:ℕ):ℝ) := by
  intro z h1 h2 ht
  have right : ∀ w : ℂ, w.re = 2 →
      ‖full w‖ ≤ Real.exp (adjointLogCap E 2) * (4/3:ℝ)^(E.card*3) :=
    fun w hw => adjoint_full_right_edge E a ha β hb full w hw
      (euler w (by rw [hw]; norm_num))
  exact adjoint_convexity_arch k hk full full hf ε hε N _ K weight hN hK cap large fe
    right right order z h1 h2 ht

end QuadraticTwists.Hilbert.Hecke
