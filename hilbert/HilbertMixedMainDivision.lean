import HilbertMixedRealCells
import HilbertMixedDivision

/-! §25. The denominator cancels before adding the two cells.
There is no division by either torus product. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (E : Finset (FinitePlace F)) (n : InfinitePlace F → ℕ)

theorem mixed_main_division (hn : ∀ j, 3 ≤ n j)
    (hf : ∀ j, MixedFourierLaw (n j)) (he : ∀ j, Even (n j+1))
    (weyl : Bool) (B m : ℂ) :
    (↑(Real.sqrt (absDiscWW F) * zetaWW E):ℂ) * B * m * mixedRealCells n weyl /
      (mixedDen E n:ℂ) = (if weyl then mixedInfinitySign n else 1) * B * m := by
  have hd : (mixedDen E n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mixed_den_pos E n hn).ne'
  rw [div_eq_iff hd,mixed_real_cells n hn hf he,mixedDen,spectralDen]
  simp only [Complex.ofReal_mul]
  ring

def mixedBPlus (B W : ℂ) : ℂ := B + mixedInfinitySign n * W

theorem mixed_main_pair (hn : ∀ j, 3 ≤ n j)
    (hf : ∀ j, MixedFourierLaw (n j)) (he : ∀ j, Even (n j+1))
    (B W m : ℂ) :
    ((↑(Real.sqrt (absDiscWW F) * zetaWW E):ℂ) * B * m * mixedRealCells n false +
      (↑(Real.sqrt (absDiscWW F) * zetaWW E):ℂ) * W * m * mixedRealCells n true) /
      (mixedDen E n:ℂ) = mixedBPlus n B W * m := by
  rw [add_div,mixed_main_division E n hn hf he,mixed_main_division E n hn hf he]
  simp [mixedBPlus,add_mul]

end QuadraticTwists.Hilbert.Hecke
