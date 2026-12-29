import HilbertMixedBProduct
import HilbertMixedMainDivision

/-! §24, lines 5387–5395. The constants B = ∏ B(f_v), B^w = ∏ B^w(f_v)
and B₊ = B + ε_∞ B^w in spectral form. For even weights k_v = n_v + 1
the sign ε_∞ = ∏ i^{k_v} is the real number ∏ (−1)^{k_v/2}, the two
products are the real Plancherel integrals of A and of A times the
local sign, and B₊ is real. This is the main term B + ε·B^w used in
the first moment of §28. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F]

theorem mixed_infinity_sign_real [IsTotallyReal F] (n : InfinitePlace F → ℕ)
    (even : ∀ j, Even (n j+1)) :
    mixedInfinitySign n = ((∏ j, (-1:ℝ)^((n j+1)/2) : ℝ) : ℂ) ∧
    ((∏ j, (-1:ℝ)^((n j+1)/2)) = 1 ∨ (∏ j, (-1:ℝ)^((n j+1)/2)) = -1) := by
  constructor
  · rw [mixedInfinitySign,Complex.ofReal_prod]
    refine prod_congr rfl fun j _ => ?_
    obtain ⟨r,hr⟩ := even j
    rw [hr,← two_mul,Nat.mul_div_cancel_left r (by norm_num : 0 < 2),pow_mul,Complex.I_sq]
    push_cast
    rfl
  · have h : ∀ s : Finset (InfinitePlace F),
        (∏ j ∈ s, (-1:ℝ)^((n j+1)/2)) = 1 ∨ (∏ j ∈ s, (-1:ℝ)^((n j+1)/2)) = -1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact Or.inl prod_empty
      | @insert j s hj ih =>
        rw [prod_insert hj]
        rcases neg_one_pow_eq_or ℝ ((n j+1)/2) with h1 | h1 <;> rcases ih with h2 | h2 <;>
          rw [h1,h2] <;> norm_num
    exact h univ

variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    {d : FinitePlace F → ℕ} (L : ∀ w ∈ E, TracePlace w (τ w) (d w))

theorem mixed_spectral_real (D : ∀ w hw, MixedFamily w (L w hw)) :
    mixedExceptionalSpectral E τ L D false =
      ((∏ v ∈ E, if hv : v ∈ E then ∫ x, (L v hv).B.A x ∂(L v hv).pl else 1 : ℝ) : ℂ) ∧
    mixedExceptionalSpectral E τ L D true =
      ((∏ v ∈ E, if hv : v ∈ E then
        ∫ x, (L v hv).B.A x * labelSign ((D v hv).label x).2 ∂(L v hv).pl else 1 : ℝ) : ℂ) := by
  constructor
  · rw [← Finset.prod_coe_sort E,Complex.ofReal_prod]
    unfold mixedExceptionalSpectral
    refine prod_congr rfl fun w _ => ?_
    rw [dif_pos w.property]
    simp only [Bool.false_eq_true,if_false]
    exact integral_ofReal
  · rw [← Finset.prod_coe_sort E,Complex.ofReal_prod]
    unfold mixedExceptionalSpectral
    refine prod_congr rfl fun w _ => ?_
    rw [dif_pos w.property]
    simp only [if_true]
    refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) integral_ofReal
    exact (Complex.ofReal_mul _ _).symm

theorem mixed_bplus_real [IsTotallyReal F] (n : InfinitePlace F → ℕ)
    (even : ∀ j, Even (n j+1))
    (hexc : ∀ w ∈ E, BallConductor (F:=F) w (τ w) (d w))
    (D : ∀ w hw, MixedFamily w (L w hw)) :
    let m := fun v => if hv : v ∈ E then ∫ x, (L v hv).B.A x ∂(L v hv).pl else 1
    let z := fun v => if hv : v ∈ E then
      ∫ x, (L v hv).B.A x * labelSign ((D v hv).label x).2 ∂(L v hv).pl else 1
    let ε := ∏ j, (-1:ℝ)^((n j+1)/2)
    mixedBPlus n (mixedBProduct E τ L false) (mixedBProduct E τ L true) =
      (((∏ v ∈ E, m v) + ε * (∏ v ∈ E, z v) : ℝ) : ℂ) ∧
    (mixedBPlus n (mixedBProduct E τ L false) (mixedBProduct E τ L true)).re =
      (∏ v ∈ E, m v) + ε * (∏ v ∈ E, z v) ∧
    (mixedBPlus n (mixedBProduct E τ L false) (mixedBProduct E τ L true)).im = 0 := by
  intro m z ε
  have e : mixedBPlus n (mixedBProduct E τ L false) (mixedBProduct E τ L true) =
      (((∏ v ∈ E, m v) + ε * (∏ v ∈ E, z v) : ℝ) : ℂ) := by
    rw [mixedBPlus,mixed_b_product E τ L hexc D false,mixed_b_product E τ L hexc D true,
      (mixed_spectral_real E τ L D).1,(mixed_spectral_real E τ L D).2,
      (mixed_infinity_sign_real n even).1,← Complex.ofReal_mul,← Complex.ofReal_add]
  exact ⟨e,by rw [e,Complex.ofReal_re],by rw [e,Complex.ofReal_im]⟩

end QuadraticTwists.Hilbert.Hecke
