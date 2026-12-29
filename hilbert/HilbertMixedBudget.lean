import HilbertMixedFormula

/-! §25. Charge excluded places only to a fixed ideal. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
  {S : Set (Ideal (𝓞 F))} {K : ℝ}
  (E : Finset (FinitePlace F)) (d : FinitePlace F → ℕ)

def mixedModulus : Ideal (𝓞 F) :=
  ∏ w ∈ E, w.maximalIdeal.asIdeal ^ d w

theorem mixed_modulus_ne : mixedModulus E d ≠ ⊥ :=
  prod_ne_zero_iff.mpr fun w _ => pow_ne_zero _ w.maximalIdeal.ne_bot

theorem mixed_budget (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)
    (r : Places S K → ℕ) (t : Fˣ)
    (h : ∀ w : FinitePlace F, w ∉ E →
      w (t:F) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ) ^ mixedPower r w)
    (cap : ∀ w ∈ E, w (t:F) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)^d w) :
    mixedRadical (mixedActive E r t) ≤
      (Ideal.absNorm (idealIndex r):ℝ)^2 * (Ideal.absNorm (mixedModulus E d):ℝ) *
        |(Algebra.norm ℚ (t:F):ℝ)| := by
  have hb : (∏ w ∈ E, w (t:F)) ≤ (Ideal.absNorm (mixedModulus E d):ℝ) := by
    simp only [mixedModulus,map_prod,map_pow,Nat.cast_prod,Nat.cast_pow]
    exact prod_le_prod (fun w _ => w.val.nonneg _) cap
  have ha := mixed_active_square E bad r t h
  have hc := mul_le_mul ha hb (prod_nonneg fun w _ => w.val.nonneg _) (sq_nonneg _)
  have ht := mul_le_mul_of_nonneg_right hc (abs_nonneg (Algebra.norm ℚ (t:F):ℝ))
  rw [mul_assoc (mixedRadical _),mul_assoc (mixedRadical _),mixed_active_formula,mul_one] at ht
  exact ht

end QuadraticTwists.Hilbert.Hecke
