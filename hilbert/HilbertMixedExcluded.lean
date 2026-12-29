import HilbertMixedTranslatedCover
import HilbertMixedBound

/-! §25. Uniform support and finite majorant for the translated regular test. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
variable {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)

def mixedExcluded (t : K) (p : K × K) : ℂ :=
  τ p.2 * mixedOriginal w L (mixedMatrix p.1 (some t) p.2 * rowScale L.Δ 1)

def mixedMajor (B : ℝ) (t : K) (i : ℕ) : K × K → ℝ :=
  Set.indicator {p | integralMatrix w (mixedMatrix p.1 (some t) p.2) i} (fun _ => B)

theorem mixed_excluded_cover (hc : BallConductor (F:=F) w τ d) :
    ∃ (B : ℝ) (l : Finset ℕ), 0 ≤ B ∧ ∀ (t : K) (p : K × K),
      ‖mixedExcluded w L t p‖ ≤ ∑ i ∈ l, mixedMajor w B t i p ∧
      (mixedExcluded w L t p ≠ 0 → ‖t‖ ≤ q^(l.sup id)) := by
  obtain ⟨B,l,hB,h⟩ := mixed_translated_cover w L
  refine ⟨B,l,hB,fun t p => ?_⟩
  have ha := h (mixedMatrix p.1 (some t) p.2)
  have hp (i : ℕ) : 0 ≤ mixedMajor w B t i p := Set.indicator_nonneg (fun _ _ => hB) _
  by_cases hn : mixedExcluded w L t p = 0
  · exact ⟨by rw [hn,norm_zero]; exact sum_nonneg fun i _ => hp i,fun h => (h hn).elim⟩
  obtain ⟨i,hi,hm⟩ := ha.2 (right_ne_zero_of_mul hn)
  constructor
  · rw [mixedExcluded,norm_mul,(conductor_character w hc).2,one_mul]
    refine ha.1.trans (le_trans ?_ (single_le_sum (f := fun j => mixedMajor w B t j p)
      (fun j _ => hp j) hi))
    exact le_of_eq (Set.indicator_of_mem (show p ∈ {x : K × K |
      integralMatrix w (mixedMatrix x.1 (some t) x.2) i} from hm) (fun _ => B)).symm
  intro _
  obtain ⟨j,_,hj,_⟩ := (mixed_regular_shell w p.1 t p.2 i).mp hm
  have hq : 1 ≤ q := le_of_lt (by exact_mod_cast
    NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  rw [← Real.rpow_natCast]
  exact hj.trans (Real.rpow_le_rpow_of_exponent_le hq
    ((sub_le_self _ (Nat.cast_nonneg j)).trans (Nat.cast_le.mpr (le_sup (f := id) hi))))

end QuadraticTwists.Hilbert.Hecke
