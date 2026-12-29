import HilbertAdjointNormProduct

/-! §29, v1 lines 6759–6775. The unchanged part of the two Whittaker
norm formulas, including their common local divisor, is denoted by C.
The two local vectors must belong to the same representation in applications. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
set_option maxHeartbeats 600000

def adjointZetaOne : ℝ := (1 - q⁻¹)⁻¹
def adjointZetaTwo : ℝ := (1 - (q⁻¹)^2)⁻¹

theorem adjoint_enlarge_mass (g : AdjointGoodData w) (A : ℝ)
    (hA : let r := (↑q : ℂ)⁻¹
          let a := (g.α : ℂ)
          (A : ℂ) = ((1-a^2*r)*(1-r)*(1-(a⁻¹)^2*r))⁻¹) :
    let N := ∫ y, ‖adjointNewvector w g.T g.u y‖^2 ∂g.ν
    N = adjointZetaOne w * A / adjointZetaTwo w ∧
      adjointZetaOne w ≠ 0 ∧ A ≠ 0 ∧ adjointZetaTwo w ≠ 0 := by
  intro N
  have h : (N : ℂ) / (↑(adjointZetaOne w * A / adjointZetaTwo w : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_div,Complex.ofReal_mul,hA]
    simp only [adjointZetaOne,adjointZetaTwo,Complex.ofReal_inv,Complex.ofReal_sub,
      Complex.ofReal_one,Complex.ofReal_pow]
    exact adjoint_good_ratio w g
  have e : N / (adjointZetaOne w * A / adjointZetaTwo w) = 1 := by exact_mod_cast h
  have hn : adjointZetaOne w * A / adjointZetaTwo w ≠ 0 := by
    intro hz
    simp [hz] at e
  refine ⟨(div_eq_iff hn).mp e |>.trans (one_mul _),?_,?_,?_⟩ <;>
    intro hz <;> simp [hz] at hn

/-- J and U are the incomplete adjoint and incomplete zeta at two.
Deleting w divides these by A and ζ_w(2), respectively. D stands for
the common √D c_k factor, and b and b' are squared Fourier scalars. -/
theorem adjoint_enlarge (S : Finset (FinitePlace F)) (hw : w ∉ S)
    (g : AdjointGoodData w) {τ : fieldAt w → ℂ} {d : ℕ}
    (L : TracePlace w τ d) (σ : L.D.Ω) (A : ℝ)
    (hA : let r := (↑q : ℂ)⁻¹
          let a := (g.α : ℂ)
          (A : ℂ) = ((1-a^2*r)*(1-r)*(1-(a⁻¹)^2*r))⁻¹)
    (C b b' D J U : ℝ) (hD : D ≠ 0)
    (ho : 1 = C * b * (∫ y, ‖adjointNewvector w g.T g.u y‖^2 ∂g.ν))
    (hn : 1 = C * b' * (∫ y, ‖whittakerAt w L σ (L.h σ) y‖^2 ∂L.P.ν)) :
    let Z := ∏ v ∈ S, adjointZetaOne v
    let Z' := ∏ v ∈ insert w S, adjointZetaOne v
    let m := b / (D * Z)
    let m' := b' / (D * Z')
    let P := A / adjointZetaTwo w
    let W := J / U
    let W' := (J / A) / (U / adjointZetaTwo w)
    b' = b * (adjointZetaOne w * P) ∧ Z' = adjointZetaOne w * Z ∧
    W = W' * P ∧ m' = m * P ∧ m' / m = P ∧ m' * W' = m * W := by
  intro Z Z' m m' P W W'
  obtain ⟨e,h₁,ha,h₂⟩ := adjoint_enlarge_mass w g A hA
  rw [(adjoint_unit_norm w L σ).2,mul_one] at hn
  have hc : C ≠ 0 := by intro h; simp [h] at hn
  have hb : b ≠ 0 := by intro h; simp [h] at ho
  have hZ : Z ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun v _ => inv_ne_zero (sub_ne_zero.mpr ?_)
    have hv : 1 < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    exact (inv_lt_one_of_one_lt₀ hv).ne'
  have hZ' : Z' = adjointZetaOne w * Z := prod_insert hw
  have hs : b' = b * (adjointZetaOne w * P) := by
    rw [e,mul_div_assoc,mul_assoc] at ho
    exact mul_left_cancel₀ hc (hn.symm.trans ho)
  have hW : W = W' * P := by
    unfold W W' P
    by_cases hu : U = 0
    · simp [hu]
    field_simp
    ring
  have hM : m' = m * P := by
    unfold m' m
    rw [hs,hZ']
    field_simp
    ring
  have hm : m ≠ 0 := div_ne_zero hb (mul_ne_zero hD hZ)
  refine ⟨hs,hZ',hW,hM,?_,?_⟩
  · rw [hM,mul_div_cancel_left₀ _ hm]
  · rw [hM,hW]; ring

end QuadraticTwists.Hilbert.Hecke
