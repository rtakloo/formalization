import HilbertRawOpen
import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-! §24. Actual discriminant and deleted zeta factors. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset
variable {F : Type} [Field F] [NumberField F]

def absDiscWW (F : Type) [Field F] [NumberField F] : ℝ := (NumberField.discr F).natAbs

def zetaWW (E : Finset (FinitePlace F)) : ℝ :=
  ∏ w ∈ E, (1 - (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)⁻¹)⁻¹

theorem disc_bound (F : Type) [Field F] [NumberField F] : 1 ≤ absDiscWW F := by
  unfold absDiscWW
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero F))

theorem zeta_bound (E : Finset (FinitePlace F)) : 1 ≤ zetaWW E := by
  unfold zetaWW
  refine le_trans (show (1:ℝ) ≤ ∏ _ ∈ E, (1:ℝ) by simp) ?_
  apply prod_le_prod (fun _ _ => zero_le_one)
  intro w _
  have h : 1 < (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ) := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  exact one_le_inv₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ h)) |>.mpr
    (sub_le_self _ (by positivity))

theorem ww_den_pos (E : Finset (FinitePlace F)) (n : InfinitePlace F → ℕ) (hn : ∀ j, 3 ≤ n j) :
    0 < Real.sqrt (absDiscWW F) * zetaWW E * ∏ j, projMass (n j) := by
  have hd := zero_lt_one.trans_le (disc_bound F)
  have hz := zero_lt_one.trans_le (zeta_bound E)
  apply mul_pos (by positivity)
  apply prod_pos
  intro j _
  have hj : 0 < n j := lt_of_lt_of_le (by decide) (hn j)
  unfold projMass
  positivity

end QuadraticTwists.Hilbert.Hecke
