import HilbertDiagonalMass
import HilbertConductorAxis
import HilbertWW

/-! §25. The exact signed diagonal, conditional only on the local
exceptional scalar, the norm of the different and the character and
measure data. No family of auxiliary averaging spaces is required. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "𝔡" => differentIdeal ℤ (𝓞 F)
attribute [local instance] adelicMeas adelicBorel localMeas localBorel localProper hHaar
  axisIntMeas axisIntBorel

theorem axis_local (w : P) (ψ : U → ℂ) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (y : fieldAt w) (hy : ψ (singlePlace w y) ≠ 1) (r : ℕ) :
    (if Even r then ∫ x, axisChar w ψ y r x ∂axisProb w else 0) =
      if r = 0 then 1 else 0 := by
  letI := axis_inv w
  exact local_ww (axisProb w) _ r (axis_char_add w ψ ha y r)
    (fun hr => ⟨axis_prob w,fun x => by simp [axisChar,hr]⟩)
    (fun i hi he => axis_char_nontrivial w ψ y hy r (by omega))

variable [IsTotallyReal F] {S : Set (Ideal (𝓞 F))} {K : ℝ}

theorem signed_diagonal (μ : Measure U) [μ.IsAddHaarMeasure]
    (n : V → ℕ) (r : Places S K → ℕ) (E : Finset P)
    (hE : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)
    (h : ∀ w ∉ E, localExponent 𝔡 w = 0)
    (hD : Ideal.absNorm 𝔡 = (NumberField.discr F).natAbs)
    (hm : μ (stdBox F) = ∏ w ∈ E, differentScale (localExponent 𝔡) w)
    (t : LocalTests F) (D : ℂ) (ψ : U → ℂ) (τ : ∀ w : P, fieldAt w → ℂ)
    (ha : ∀ x y, ψ (x+y) = ψ x * ψ y) (hψ : ψ 0 = 1)
    (hτ : ∀ w, Continuous (τ w))
    (h0 : ∀ w ∉ E, ∀ y ∈ w.maximalIdeal.adicCompletionIntegers F, τ w y = 1)
    (hp : ∀ y, ψ y = (∏ᶠ w, τ w (y.2 w.maximalIdeal)) * ∏ j, charOne (archCoord j (y.1 j)))
    (hc : ∀ w ∉ E, ∃ y, ‖y‖ ≤ (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ) ∧ τ w y ≠ 1)
    (B : ℝ) (b : P → ℂ) (hb : exceptionalIdentity E t τ b) (hB : (∏ w ∈ E, b w) = B) :
    (∫ x, ψ (-x) * upperOrbital (eulerTest n r E t) D 1 x ∂μ) =
      (↑(Real.sqrt (absDiscWW F) * zetaWW E * B):ℂ) * (∏ j, realUpper (n j)) *
        (∏ q, if r q = 0 then (1:ℂ) else 0) / D := by
  by_cases hr : r = 0
  · subst r
    rw [unit_integral μ n E t D ψ τ hτ h0 hp,← mul_assoc,
      exceptional_diagonal_mass E h hD μ hm t τ b hb,hB,← Complex.ofReal_mul]
    simp
  have hz : (∏ q, if r q = 0 then (1:ℂ) else 0) = 0 := by
    obtain ⟨q,hq⟩ := Function.ne_iff.mp hr
    exact prod_eq_zero (mem_univ q) (if_neg hq)
  rw [diagonal_nonunit n r (mt (index_unit r).mp hr) E hE t D μ ψ τ ha hψ h0 hp hc,
    hz,mul_zero,zero_div]

end QuadraticTwists.Hilbert.Hecke
